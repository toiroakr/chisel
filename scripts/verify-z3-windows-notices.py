#!/usr/bin/env python3
"""Verify the pinned Zig 0.15.2 source inputs covered by Windows Z3 notices."""

import hashlib
import pathlib

SOURCES = {
    "lib/libc/include/any-windows-any/pthread_compat.h": "7371f2fe2c4fba1a573e43d37ee22c633ae70fdd161996446e604aeb6da126ba",
    "lib/libc/include/any-windows-any/pthread_signal.h": "46915f25fb94f61ac4bdfa9b38736e6524a5b36bc42b00f7e87526fbc24287a6",
    "lib/libc/include/any-windows-any/pthread_time.h": "08f987b1f590419dd1e9f7b55871422aacf96b476e99b0bca9fe58743a5c8657",
    "lib/libc/include/any-windows-any/stdarg.h": "a8d9a1579cba5e022684e5b01b6a210a3939a6513f3a5edb7590bd3fb5b18f4b",
    "lib/libcxx/include/__format/escaped_output_table.h": "ac8a56e75ef8d9fdc49accddf96477c01fee3d76d7b246e51c43f161d191c4cf",
    "lib/libcxx/include/__format/extended_grapheme_cluster_table.h": "535388576e8f1e29acff76550f8b29ff47ef243eafca63eed678b672154f6491",
    "lib/libcxx/include/__format/indic_conjunct_break_table.h": "c640b17f19712dc1c65a10910802c7c18a01e1bc6346ea98b0d0bc4b78bae24b",
    "lib/libcxx/include/__format/width_estimation_table.h": "1e2178a62d5d61480c4e0f3010e4f3ea3f13f753198be3d2b1a50c95fafe1d48",
    "lib/libcxx/src/ryu/d2fixed.cpp": "2cce59c494dd4ab78c80438a7a417f277cd5ab407a034ced39535b7a9b19b494",
    "lib/libcxx/src/ryu/d2s.cpp": "9dd8a9344dbb140a43840e0494496ae116d4f6e69a8ad63f2e79fead689bc7a2",
    "lib/libcxx/src/ryu/f2s.cpp": "427dc841a9bc603d1336d992d1275e33ad7b82c465f8bef2d69c96c6b944bca3",
}

NOTICES = {
    "licenses/z3.txt": "59b1d689083906ea906f5e02b4a9cca54988760ee1c8836442d096ae0fdde567",
    "licenses/zig.txt": "5c537d6853e005298a285d508cff9ac7192cea23576c840d485b2b586a7ff177",
    "licenses/mingw-w64.txt": "99a69660981156c21336fdb5661f89341b013c94e4bf9e1c7467b4745718397f",
    "licenses/zig-libcxx.txt": "539dd7aed86e8a4f12cbdd0e6c50c189c7d74847e4fecc64ce2c6ee3a01da38b",
    "licenses/zig-libcxxabi.txt": "e2b35be49f7284a45b7baca8fc7b3ab7440e7902392b2528a457816b5bb2a15c",
    "licenses/zig-libunwind.txt": "b5efebcaca80879234098e52d1725e6d9eb8fb96a19fce625d39184b705f7b6d",
    "licenses/zig-mingw-pthread.txt": "335ce9e2445e2faf6d8eeac4e572f3db3d284d01e90b68546ebb3334ad2c4d37",
    "licenses/zig-mingw-stdarg.txt": "2ada156707ddee3ab5bc5791f3843a3433cd1704b28b6d0bb9b596091fdbce39",
    "licenses/zig-libcxx-unicode.txt": "c9d56d2e6aad661aae3f9e9a15cc3f305e23343e4eb1fdd6b62f6ffa3cc25899",
    "licenses/zig-libcxx-ryu.txt": "416355e159741478a5cb090bbdf108b52d15c3f909a36644a196af520cdaba9e",
}


def verify_notices(repository: pathlib.Path) -> None:
    for relative, expected in NOTICES.items():
        actual = hashlib.sha256((repository / relative).read_bytes()).hexdigest()
        if actual != expected:
            raise RuntimeError(f"Unexpected complete notice {relative}: {actual}")


def main() -> None:
    import ziglang

    zig_root = pathlib.Path(ziglang.__file__).parent
    for relative, expected in SOURCES.items():
        actual = hashlib.sha256((zig_root / relative).read_bytes()).hexdigest()
        if actual != expected:
            raise RuntimeError(f"Unexpected Zig 0.15.2 source {relative}: {actual}")
    verify_notices(pathlib.Path(__file__).resolve().parent.parent)
    print(f"Verified {len(SOURCES)} Zig 0.15.2 source files and {len(NOTICES)} complete notices")


if __name__ == "__main__":
    main()
