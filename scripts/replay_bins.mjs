// Reconstruct the exact Lean input from the released ASCII transcript.
// Run node scripts/replay_bins.mjs [--write] path/to/base_out.txt.
// --write replaces only the delimited data block. The default compares it.
import { readFileSync, writeFileSync } from "node:fs"
import { fileURLToPath } from "node:url"

const args = process.argv.slice(2)
const write = args.includes("--write")
const inputs = args.filter(x => x !== "--write")
if (inputs.length !== 1) throw new Error("Expected exactly one transcript")
const src = inputs[0]
const dst = fileURLToPath(new URL("../Level/Advance/Gpu.lean", import.meta.url))
const transcript = readFileSync(src, "utf8").replaceAll("\r\n", "\n")
const rows = [...transcript.matchAll(/^d=\[(\d+),(\d+)\] N=(\d+) convolution upper (\d+)\/(\d+)$/gm)]
  .map(row => row.slice(1).map(BigInt)).reverse()
const trivial = transcript.match(/^Trivial interval 0 through (\d+) verified; 136 other intervals$/m)
if (rows.length !== 136 || !trivial) throw new Error("Incomplete transcript")
rows.unshift([0n, BigInt(trivial[1]), 8n, 1n, 1n])
const num = 9975303n * 1013n * 2n ** 60n
const den = 10000000n * 1000n
let start = 0n
for (const [lo, hi, i, a, b] of rows) {
  if (lo !== start || lo > hi || i < 8n || i > 26n || !b) throw new Error("Invalid interval at " + lo)
  if ((hi + 13n) ** 17n * a ** 10n * den ** 10n > num ** 10n * b ** 10n)
    throw new Error("Failed endpoint comparison at " + hi)
  start = hi + 1n
}
if (start !== 267725467120047n - 13n) throw new Error("Incorrect final endpoint")
const open = "-- BEGIN RELEASED BINS\n"
const close = "\n-- END RELEASED BINS"
const lean = readFileSync(dst, "utf8").replaceAll("\r\n", "\n")
const begin = lean.indexOf(open)
const end = lean.indexOf(close)
if (begin < 0 || end <= begin) throw new Error("Cannot find the marked Lean list")
const data = rows.map(([lo, hi, i, a, b]) =>
  "    ⟨" + lo + ", " + hi + ", " + i + ",\n      " + a + ",\n      " + b + "⟩").join(",\n")
const next = lean.slice(0, begin + open.length) + data + lean.slice(end)
if (next !== lean && !write) throw new Error("Lean inputs differ from the transcript")
if (next !== lean) writeFileSync(dst, next, "utf8")
console.log(rows.length + " bins, " + start + " integer distances, exact endpoint bounds and transcript agree")
