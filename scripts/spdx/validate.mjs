import { createHash } from "node:crypto";
import { readFile } from "node:fs/promises";
import Ajv from "ajv";

// Official spdx/spdx-spec v2.3 schemas/spdx-schema.json (Draft 7).
const schema = await readFile(process.argv[2]);
if (createHash("sha256").update(schema).digest("hex") !==
    "239208b7ac287b3cf5d9a9af23f9d69863971102a5e1587a27a398b43490b89b") {
  throw new Error("SPDX 2.3 schema digest mismatch");
}
const validate = new Ajv({ strict: true }).compile(JSON.parse(schema));
const document = JSON.parse(await readFile(process.argv[3], "utf8"));
if (!validate(document)) throw new Error(JSON.stringify(validate.errors));
if (document.spdxVersion !== "SPDX-2.3") throw new Error("Expected SPDX-2.3");
