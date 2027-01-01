import "../../src/vitest.js";
import { checkMachine, replayMachine } from "../../src/verification.js";
import { expect, test } from "vitest";
import { orderSpec } from "./order.model.js";
import { OrderService } from "./order-service.js";

test("the rules agree with each other", () => {
  expect(checkMachine(orderSpec)).toBeHeld();
});

test("the service follows the rules", async () => {
  let service = new OrderService();
  const report = await replayMachine(orderSpec, {
    reset: () => { service = new OrderService(); },
    run: command => service[command](),
    read: () => ({ status: service.status, refunded: service.refunded }),
  });
  expect(report).toHavePassed();
});
