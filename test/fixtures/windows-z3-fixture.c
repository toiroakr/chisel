/* Native Windows child-process fixture: never used as a real solver. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <windows.h>

int main(void) {
    const char *mode = getenv("CHISEL_TEST_Z3_FIXTURE_MODE");
    if (!mode) return 2;
    if (!strcmp(mode, "extra")) { puts("unsat\nextra"); return 0; }
    if (!strcmp(mode, "stderr")) { puts("unsat"); fputs("error\n", stderr); return 0; }
    if (!strcmp(mode, "exit")) { puts("unsat"); return 1; }
    if (strcmp(mode, "hang")) return 2;
    const wchar_t *marker = _wgetenv(L"CHISEL_TEST_Z3_FIXTURE_PID");
    if (!marker) return 2;
    FILE *file = _wfopen(marker, L"w");
    if (!file) return 2;
    fprintf(file, "%lu\n", (unsigned long)GetCurrentProcessId());
    if (fclose(file)) return 2;
    Sleep(INFINITE);
    return 2;
}
