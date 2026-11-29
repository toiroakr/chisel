export interface LockEntry {
  dev?: boolean;
  version?: string;
  resolved?: string;
  integrity?: string;
  dependencies?: Record<string, string>;
  optionalDependencies?: Record<string, string>;
}

export interface PackageLock {
  lockfileVersion?: number;
  packages?: Record<string, LockEntry>;
}

export function runtimeEntries(lock: PackageLock): Map<string, string>;
export function runtimeChanged(before: PackageLock, after: PackageLock): boolean;
