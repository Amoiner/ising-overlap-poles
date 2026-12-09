// Run with Node.js. This Float64 calculation checks example normalizations and parities.

const sum = (values) => values.reduce((total, value) => total + value, 0);
const product = (values) => values.reduce((total, value) => total * value, 1);
const dot = (left, right) => sum(left.map((value, i) => value * right[i]));

function transferCorrelation(width, t, u, r, s) {
  const sites = Array.from({ length: width }, (_, index) => index);
  const states = Array.from({ length: 2 ** width }, (_, index) => index);
  const spin = (state, site) => (state & (1 << site)) === 0 ? -1 : 1;
  const rowWeight = states.map((state) => Math.sqrt(product(sites.map((site) => (
    1 + u * spin(state, site) * spin(state, (site + 1) % width)
  )))));
  const transfer = states.map((left) => states.map((right) => (
    rowWeight[left] * rowWeight[right] * product(sites.map((site) => (
      1 + t * spin(left, site) * spin(right, site)
    )))
  )));
  const multiply = (vector) => transfer.map((row) => dot(row, vector));

  let vacuum = states.map(() => 1 / Math.sqrt(states.length));
  for (let iteration = 0; iteration < 200; iteration++) {
    const updated = multiply(vacuum);
    const norm = Math.sqrt(dot(updated, updated));
    vacuum = updated.map((value) => value / norm);
  }
  const multiplied = multiply(vacuum);
  const topEigenvalue = dot(vacuum, multiplied);
  const relativeResidual = Math.sqrt(sum(multiplied.map((value, i) => (
    (value / topEigenvalue - vacuum[i]) ** 2
  ))));

  const transverseSite = ((s % width) + width) % width;
  let propagated = vacuum.map((value, state) => value * spin(state, transverseSite));
  for (let step = 0; step < Math.abs(r); step++) {
    propagated = multiply(propagated).map((value) => value / topEigenvalue);
  }
  return {
    correlation: dot(propagated, vacuum.map((value, state) => value * spin(state, 0))),
    relativeResidual,
  };
}

function formFactorCorrelation(width, t, u, r, s) {
  const gamma = (q) => Math.acosh(
    ((1 + t * t) * (1 + u * u) - 2 * u * (1 - t * t) * Math.cos(q))
    / (2 * t * (1 - u * u)),
  );
  const periodic = Array.from({ length: width }, (_, j) => 2 * Math.PI * j / width);
  const antiperiodic = Array.from({ length: width }, (_, j) => 2 * Math.PI * (j + 0.5) / width);
  const inverseLambda = (sum(antiperiodic.map(gamma)) - sum(periodic.map(gamma))) / 2;
  function nu(q) {
    const term = (p) => Math.log(Math.sinh((gamma(q) + gamma(p)) / 2));
    return sum(antiperiodic.map(term)) - sum(periodic.map(term));
  }
  const xiT = Math.exp((sum(periodic.map(nu)) - sum(antiperiodic.map(nu))) / 4);
  const sinh2K1 = 2 * t / (1 - t * t);
  const sinh2K2 = 2 * u / (1 - u * u);
  const xi = Math.abs(1 - (sinh2K1 * sinh2K2) ** -2) ** 0.25;
  const anisotropy = sinh2K2 / sinh2K1;
  const odd = t < (1 - u) / (1 + u);
  let real = 0;
  let imag = 0;
  for (let mask = 0; mask < 2 ** width; mask++) {
    const selected = periodic.filter((_, j) => (mask & (1 << j)) !== 0);
    const particles = selected.length;
    if ((particles % 2 !== 0) !== odd) continue;
    // Enumerating unordered subsets has already canceled the 1/n! factor.
    let amplitude = anisotropy ** (particles ** 2 / 2) / width ** particles;
    for (let j = 0; j < particles; j++) {
      const q = selected[j];
      amplitude *= Math.exp(-Math.abs(r) * gamma(q) - nu(q)) / Math.sinh(gamma(q));
      for (let i = 0; i < j; i++) {
        const p = selected[i];
        amplitude *= (Math.sin((q - p) / 2) / Math.sinh((gamma(q) + gamma(p)) / 2)) ** 2;
      }
    }
    const angle = s * sum(selected);
    real += amplitude * Math.cos(angle);
    imag += amplitude * Math.sin(angle);
  }
  const prefactor = xi * xiT * Math.exp(-Math.abs(r) * inverseLambda);
  return { real: real * prefactor, imag: imag * prefactor };
}

const displacements = [[0, 0], [1, 0], [0, 1], [2, 1], [-3, -2]];
const cases = [
  [4, 0.81, 0.39], [4, 0.20, 0.30], [4, 0.61, 0.27],
  [6, 0.69, 0.36], [6, 0.25, 0.35],
  // The zero mode is small on the two sides of t = 0.5625 for u = 0.28.
  [4, 0.562, 0.28], [4, 0.563, 0.28],
];

for (const [width, t, u] of cases) {
  let maxDifference = 0;
  let maxResidual = 0;
  for (const [r, s] of displacements) {
    const transfer = transferCorrelation(width, t, u, r, s);
    const formFactor = formFactorCorrelation(width, t, u, r, s);
    maxDifference = Math.max(maxDifference, Math.hypot(
      transfer.correlation - formFactor.real, formFactor.imag,
    ));
    maxResidual = Math.max(maxResidual, transfer.relativeResidual);
  }
  console.log(`N=${width}, t=${t}, u=${u}: max difference ${maxDifference.toExponential(3)}, `
    + `relative eigenvector residual ${maxResidual.toExponential(3)}`);
}
