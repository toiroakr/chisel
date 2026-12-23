// A report that always holds `Field` where its status is `Status`, so reading the field after `report.status === "broken"` needs no second check.
// Under every other status the field stays as the report declares it.
export type Carrying<Report extends { readonly status: string }, Status extends Report["status"], Field extends keyof Report> =
  | (Report & { readonly status: Exclude<Report["status"], Status> })
  | (Report & { readonly status: Status } & { readonly [K in Field]-?: Exclude<Report[K], undefined> });
