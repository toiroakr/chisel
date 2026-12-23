import { prepareZ3 } from "../src/z3-download.js";
const binary = await prepareZ3();
if (binary === undefined) throw new Error("No managed Z3 binary for this platform");
console.log(binary);
