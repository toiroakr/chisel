// The code under test: what production runs, written without chisel.
export class OrderService {
  status: "open" | "paid" | "shipped" | "cancelled" = "open";
  refunded = false;

  async pay() {
    if (this.status !== "open") throw new Error("not open");
    this.status = "paid";
  }

  async ship() {
    if (this.status !== "paid") throw new Error("not paid");
    this.status = "shipped";
  }

  async cancel() {
    if (this.status === "shipped" || this.status === "cancelled") throw new Error("too late");
    this.refunded = this.status === "paid";
    this.status = "cancelled";
  }
}
