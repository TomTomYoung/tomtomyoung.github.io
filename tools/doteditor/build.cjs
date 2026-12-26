// Run node build.cjs /path/to/DotEditor with esbuild 0.25.
// The gallery and studio use the same renderer. Source at TomTomYoung/DotEditor 997d328.
const fs = require('node:fs'),
  path = require('node:path'),
  esbuild = require('esbuild');
const repo = path.resolve(process.argv[2]),
  source = path.join(repo, 'modules/board/animation');
const read = (f) => fs.readFileSync(path.join(source, f), 'utf8');
const common = {
  absWorkingDir: source,
  bundle: true,
  write: false,
  charset: 'utf8',
  target: 'es2020',
  format: 'esm',
  legalComments: 'inline',
};
function pack(destination, entry) {
  const out = esbuild.buildSync({ ...common, ...entry }).outputFiles[0];
  fs.writeFileSync(path.join(__dirname, destination), out.contents);
}
pack('engine.js', {
  stdin: {
    resolveDir: source,
    contents: [
      ['node-examples', 'sampleGroups'],
      ['node-effects', 'effectPoses'],
      ['image-effects', 'pictures,preparePicture,picturePreview'],
      ['painted-strikes', 'paintedStrikes'],
      ['strike-preview', 'drawStrike'],
      ['quick-strikes', 'quickPoses'],
    ]
      .map(([path, names]) => 'export {' + names + '} from "./' + path + '.js";')
      .join('\n'),
  },
});
pack('worker.js', { entryPoints: ['sketch-worker.js'] });
pack('studio.js', { entryPoints: ['studio.js'] });
const write = (f, s) => fs.writeFileSync(path.join(__dirname, f), s);
write(
  'studio.js',
  fs
    .readFileSync(path.join(__dirname, 'studio.js'), 'utf8')
    .replaceAll('modules/board/animation/sketch-worker.js', 'worker.js'),
);
write('studio.css', ['studio', 'sketch', 'nodes'].map((name) => read(name + '.css')).join('\n'));
const html = fs
  .readFileSync(path.join(repo, 'animation.html'), 'utf8')
  .replace(/<link rel="stylesheet"[^>]+>/g, '')
  .replace('</head>', '<link rel="stylesheet" href="./studio.css"></head>')
  .replace('modules/board/animation/studio.js', 'studio.js')
  .replace('target="_blank" rel="noopener" id="editor">ドット絵エディタ ↗', 'id="editor">作例集へ戻る')
  .replace('</body>', '<script type="module" src="launch.js"></script></body>');
write('studio.html', html);
fs.mkdirSync(path.join(__dirname, 'samples'), { recursive: true });
for (const name of ['Strikes-art', 'Battle-art', 'Explosion-15', 'Spell-objects']) {
  const f = 'samples/' + name + '.png';
  fs.copyFileSync(path.join(repo, f), path.join(__dirname, f));
}
