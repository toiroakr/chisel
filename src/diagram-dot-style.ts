// A box is coloured by what the model says of it, never by its name: where the machine starts, a state it passes through, an end no command leaves, and a box that breaks a law. A fill is two colours, top to bottom.
export const dotStyle = {
  // Monospaced, the slab-footed one first, as a list so a machine without it still draws in the next that it has and at last in its generic monospace.
  font: "IBM Plex Mono, JetBrains Mono, SF Mono, Menlo, monospace",
  background: "#ffffff",
  text: "#1e293b",
  line: "#8795b0",
  label: "#34435f",
  roles: {
    initial: { fill: ["#cfe0ff", "#e6efff"], border: "#4f7be0", text: "#1e293b" },
    middle: { fill: ["#e9eef5", "#f7f9fc"], border: "#94a3b8", text: "#1e293b" },
    terminal: { fill: ["#cdeed8", "#e6f8ec"], border: "#3fae6a", text: "#14532d" },
    violated: { fill: ["#fbcfcf", "#feeaea"], border: "#d94a4a", text: "#7f1d1d" },
  },
  failed: { line: "#dc2626", text: "#991b1b" },
  died: { line: "#64748b", text: "#64748b" },
  loop: { line: "#d97706", text: "#92400e" },
  legend: { fill: "#f8fafc", border: "#cbd5e1" },
} as const;
