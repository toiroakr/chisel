#!/usr/bin/env python3
"""Verify the pinned Zig 0.15.2 source inputs covered by Windows Z3 notices."""

import hashlib
import json
import pathlib
import re

RUNTIME_HEADERS = {
    "lib/libc/include/any-windows-any/assert.h": "25670472fff1c53409cfc9f0fed4539bbfa7ab892085712aac3992d880bd57d0",
    "lib/libc/include/any-windows-any/corecrt_startup.h": "bff6b333c21121d2e39d71316c72fbce25f826549cda7fcf925ba0c282be09ef",
    "lib/libc/include/any-windows-any/fcntl.h": "d5f509a50ca32e344a88a8dbab1d657ca0f035cb636e5f71a1ecb099d857fdaf",
    "lib/libc/include/any-windows-any/fenv.h": "ceb34fb7260bd8f28c54be727e36fda6ed0a6f89a814cfcbc1eb6bfacf13b2c4",
    "lib/libc/include/any-windows-any/getopt.h": "e1cbc6b45b7d387459689551adeca394aa65d17b6f7d386acaeb8b37ca0248e2",
    "lib/libc/include/any-windows-any/mbstring.h": "b150314d7b9f28f04d8dbea7d74f03e2b6c5dbebf8e89eeacd8749e35e3be2cc",
    "lib/libc/include/any-windows-any/new.h": "7aa75b06b5c654994bdbda683afe4a02f8a207420df89079ad029eacf9674d5a",
    "lib/libc/include/any-windows-any/ntstatus.h": "d0e4906fa33a4f56ce3d90814d9177b9eff6f91515278038a4f46973eb86eff3",
    "lib/libc/include/any-windows-any/ntverp.h": "af2cd369f0b774cd00e771292afc34de07527f39701ed28e3e11693a2a447fc3",
    "lib/libc/include/any-windows-any/process.h": "d2861db5d6488cb5c5c3ff87655438a5850044513cfa8d9c19c745a6bed5c154",
    "lib/libc/include/any-windows-any/pthread_unistd.h": "920925577b990df78791e757b557bf83c2c4f9a6b91e87b3178a97258b011da2",
    "lib/libc/include/any-windows-any/sec_api/mbstring_s.h": "339ce92bd48166a0f0aee0d464f8b2af8880534deb6519ebb92040dfa5aab419",
    "lib/libc/include/any-windows-any/sec_api/tchar_s.h": "8cd7f21388707e118e2e2036234a610a0b8883128ab41e22859d5dd817c5519a",
    "lib/libc/include/any-windows-any/setjmp.h": "304ed8d99e0b53939883921d90fb5bac6dba74c6f3e0a1f47984fcaab8c56131",
    "lib/libc/include/any-windows-any/sys/time.h": "e422934003a15b375953e182796d1b301972e52c4c917161b2e96f9ecff250bf",
    "lib/libc/include/any-windows-any/tchar.h": "7a490b340d62d8f4c7fd14013d697ba806a7b23d0814be0ab9e1b21d56a450c8",
    "lib/libc/include/any-windows-any/unistd.h": "c3647e5691e134b8966a3a5cac275a80c95cebd47a852313cb4fe42d3cbd28f0",
    "lib/libc/mingw/include/internal.h": "10866e69edbe2bcb6f13f5cdcbb287d86afade177867f6b5f020b6ceb41b0b40",
    "lib/libc/mingw/include/oscalls.h": "ae79a35e2455f08529d4b89e550b678f448d07b50f1bef50333f28b5672fb013",
    "lib/libc/mingw/include/sect_attribs.h": "74d18dd03aa562de28c112a0bc92dc525750547a4152a7ca1ec657937243bdeb",
    "lib/libc/mingw/misc/mb_wc_common.h": "a81de04b897fbe6ffc0017dda12aa06ec1896e611d67de85e5c3c91f4acd612e",
}

SOURCES = {
    **RUNTIME_HEADERS,
    "lib/libcxx/src/charconv.cpp": "347b5c9eaa719e28554cb911be699afd2ff6dc40d5d0c12eaee9522e830a82d1",
    "lib/libcxx/src/include/to_chars_floating_point.h": "16b3b4882654a6f0ef6a450bd158eb32720b8586f1cbcaafa06e84765bbda601",
    "lib/libc/include/any-windows-any/pthread_compat.h": "7371f2fe2c4fba1a573e43d37ee22c633ae70fdd161996446e604aeb6da126ba",
    "lib/libc/include/any-windows-any/pthread_signal.h": "46915f25fb94f61ac4bdfa9b38736e6524a5b36bc42b00f7e87526fbc24287a6",
    "lib/libc/include/any-windows-any/pthread_time.h": "08f987b1f590419dd1e9f7b55871422aacf96b476e99b0bca9fe58743a5c8657",
    "lib/libc/include/any-windows-any/pthread.h": "d3ccf27efcff918405bc81f6a4e05b244eeea8f5b412c8c91bd18b81dcb51ae4",
    "lib/libc/include/any-windows-any/semaphore.h": "d27832e85ea051f25a20f864ef08f3a4c22fe61ba9131b5b24405b6416f54336",
    "lib/libc/include/any-windows-any/sched.h": "91060cf244f2365c3f0472749db0f82e37bf32fb0f82a59e5818b05671436d5c",
    "lib/libc/mingw/winpthreads/barrier.c": "bc8dc6fb69ec64970e59d346cd8eebd54203b9ad2e51aba676d85e67c24e70ae",
    "lib/libc/mingw/winpthreads/clock.c": "5d5a7ba2ef59415b080cae0170da9b50763f4352cc1c080e231568dc264259c1",
    "lib/libc/mingw/winpthreads/cond.c": "0c189408edf1a87ba1a92807ccd42b9fb6e6397f9265aeea470028d58d6d7c2d",
    "lib/libc/mingw/winpthreads/misc.c": "f7675e5d7b94fa43d8f0be8b0a11dea56442f763e8b85172f805852ab0c45469",
    "lib/libc/mingw/winpthreads/mutex.c": "b1902b631a151d9451d646fdff6851f729296a2ec58d0b3f752f07540aa003d8",
    "lib/libc/mingw/winpthreads/nanosleep.c": "aaaa7e579bb992dea6575d0ff9e4e862d9cb222c0217bfcab525cc91a7bf4eab",
    "lib/libc/mingw/winpthreads/rwlock.c": "3410bc1626aea891c8690eedb2442c81600f9634e2f7a465e10baef8077dfcc1",
    "lib/libc/mingw/winpthreads/sched.c": "21b5569cfce648dd2c75fea05cffab92d8aa2abca64ab091e15fb8a0bf1a6cd7",
    "lib/libc/mingw/winpthreads/sem.c": "363eedca589a5acb46d42802ea2ca2fe64accff03c4c6fba552936817c306a71",
    "lib/libc/mingw/winpthreads/spinlock.c": "56cf16ed0d2a683333b84c31fd382c2bc9311e11d9fc0914dcd90168a32a0d6d",
    "lib/libc/mingw/winpthreads/thread.c": "5a6a30b36c8a6ba0f8918b0b488fb08041a416b02b342a4a4471157f9490a387",
    "lib/libc/mingw/winpthreads/barrier.h": "358eb218aa2e6751c54e0a15b9a69c9220f257be7cfbd01baa90638835bb0952",
    "lib/libc/mingw/winpthreads/cond.h": "019e886e30ed15ab165bea2c05aa5133deeb40944122390994161c7ea7dfd8b6",
    "lib/libc/mingw/winpthreads/misc.h": "c47ecde4f54a650357587cd1351d42520cf4a19e4c4df8e92c597a7588c1220b",
    "lib/libc/mingw/winpthreads/rwlock.h": "6d0a3bd1467599e2b447b3e32d36c4329a6b8e39faf0b13de74a08e6fba4ef81",
    "lib/libc/mingw/winpthreads/sem.h": "7d327f480f401771f8dffb9973c425d86965841e878478fe0386b349a68beb9b",
    "lib/libc/mingw/winpthreads/thread.h": "3c105e10217cabae5a34d1e6e83352fb4eb8a9c2cf048de8053351eb6edf6a25",
    "lib/libc/include/any-windows-any/stdarg.h": "a8d9a1579cba5e022684e5b01b6a210a3939a6513f3a5edb7590bd3fb5b18f4b",
    "lib/libcxx/include/__format/escaped_output_table.h": "ac8a56e75ef8d9fdc49accddf96477c01fee3d76d7b246e51c43f161d191c4cf",
    "lib/libcxx/include/__format/extended_grapheme_cluster_table.h": "535388576e8f1e29acff76550f8b29ff47ef243eafca63eed678b672154f6491",
    "lib/libcxx/include/__format/indic_conjunct_break_table.h": "c640b17f19712dc1c65a10910802c7c18a01e1bc6346ea98b0d0bc4b78bae24b",
    "lib/libcxx/include/__format/width_estimation_table.h": "1e2178a62d5d61480c4e0f3010e4f3ea3f13f753198be3d2b1a50c95fafe1d48",
    "lib/libcxx/src/ryu/d2fixed.cpp": "2cce59c494dd4ab78c80438a7a417f277cd5ab407a034ced39535b7a9b19b494",
    "lib/libcxx/src/ryu/d2s.cpp": "9dd8a9344dbb140a43840e0494496ae116d4f6e69a8ad63f2e79fead689bc7a2",
    "lib/libcxx/src/ryu/f2s.cpp": "427dc841a9bc603d1336d992d1275e33ad7b82c465f8bef2d69c96c6b944bca3",
    "lib/libc/include/any-windows-any/amaudio.h": "2128c3eb1ced4316831a090104ae34150537e44177b1dcfc3755bafe8b457625",
    "lib/libc/include/any-windows-any/d2dbasetypes.h": "ffd56b55b7672b384360b2d75e8829409fe9a86bd1215b644af74db4dce7c153",
    "lib/libc/include/any-windows-any/d3d10_1shader.h": "f3aa1f0e8fae827429ee8b63b8e70874009e824cab44e90d72108a19cebf0b55",
    "lib/libc/include/any-windows-any/d3d10misc.h": "b10c48c34b1b1f3ea1693c4fed5dd923490b451bc1492171c6537ef935a69384",
    "lib/libc/include/any-windows-any/d3d11shader.h": "f38ad436efb5ccd6ef0f7cbeff95d63bba1650a927efdf93f1d0447badd925dc",
    "lib/libc/include/any-windows-any/d3d9.h": "4fd5b2e4340046f31cfb5cc0c3f276074a205b8daf0a76583e4f3819a5f4deaf",
    "lib/libc/include/any-windows-any/d3d9caps.h": "c2d0e534dccaa47eb211dc491a668ab1823dea087cc5bbdc05e1d11ad46efa8f",
    "lib/libc/include/any-windows-any/d3d9types.h": "93b347196f38565688dd7fe775cfd04549b4a50e79ccf7884d3dad24f0102146",
    "lib/libc/include/any-windows-any/ddraw.h": "61d08b3a5c0d4d424eabca772f4704eb6536a6c23ca2b798f2fab345a4d76066",
    "lib/libc/include/any-windows-any/dsound.h": "dd4b92cbeacbd172668e9a6dbfec5f8340cb421af40c31a5cab6b323509732d9",
    "lib/libc/include/any-windows-any/propkey.h": "2b1b8f46802073c8fc266ee522cd1d62e1912655c7039511b6cc5b3ab860bcea",
    "lib/libc/include/any-windows-any/uiautomation.h": "d4eff3af6251c734eceae765f00e8e5ae0a1ffd54386335e35b5e89c9bc69a38",
    "lib/libc/include/any-windows-any/uiautomationcoreapi.h": "204f1d07a2dd623221003673e610035f2f18d35316f93ffa7ee4bb6117a6d36c",
    "lib/libc/include/any-windows-any/wia.h": "f5d3bd04cdeef05bf1f297428f641ecce812031deb3df318dfd616e393e87106",
    "lib/libc/mingw/complex/_cabs.c": "f951fd8b8d952c3c3ca36b9090624e4c1eb689e19b06b64eadff996f64750193",
    "lib/libc/mingw/complex/cabs.c": "d3abba1d83c7334aaeac5032e77fb618874d2b402b1cedfab5da6c8b80fe6627",
    "lib/libc/mingw/complex/cabs.def.h": "d21a5c0bc8f3bd4d8e17f16ed3f7b8fe2ed340f3986bdd05bcd6c59ba3502d5d",
    "lib/libc/mingw/complex/cabsf.c": "db223da7e4515783db0761012142b19fe05741dec640680948f7d36a51969692",
    "lib/libc/mingw/complex/cabsl.c": "52162012ce312148a96f994c068bb27800023aca21e935935ebc9199037b2e7b",
    "lib/libc/mingw/complex/cacos.c": "c7a2fd4d2949f81539dfcc1fd950f4d7c0b3fe9dfa29ec2726459d5111063bd9",
    "lib/libc/mingw/complex/cacos.def.h": "1e7da7433ceaf2d696ab1a9951787c7f92de4d32cb2ad5c948afd89df5f13769",
    "lib/libc/mingw/complex/cacosf.c": "65fda851b033423f7c2b030e8c5678a97639adef6a6b9f7fde1b2322c2b9670a",
    "lib/libc/mingw/complex/cacosh.def.h": "3c4f670aef5d99eba8e48232a141bfe522e0ee178a4c7cd27006c821c57aec22",
    "lib/libc/mingw/complex/cacosl.c": "24521e1ae5dc72affbefa439ee5f51b28a870a6e66e225fcb4bc20260723bd22",
    "lib/libc/mingw/complex/carg.c": "ad42d68511017dcab154fe0599b1e54f0fef4e2e622a684d60136a8324596e77",
    "lib/libc/mingw/complex/carg.def.h": "f15c186c5725f59cae27a38eca9ba72d5f74530eb08177c65111e2e1cffaed7e",
    "lib/libc/mingw/complex/cargf.c": "77bfbfd4c3a2a8c9827e7f345902ac70b254187e785bc22d785be5a9a3d79784",
    "lib/libc/mingw/complex/cargl.c": "3915b8bbb07522e84007090d0710cc79a9c1b092a9d428173f092092a16abcc3",
    "lib/libc/mingw/complex/casin.c": "a54ae5799b4545eb3e89dde099d97ca30880eb0f7300838e6c53b55f10727ef0",
    "lib/libc/mingw/complex/casin.def.h": "90c68a9bb8064888305d899a4c091b719e62b99d4ee1706ac6980fd43e564761",
    "lib/libc/mingw/complex/casinf.c": "70aad48c486a06d2a8890fcd8d001b26ac2dd6066bc85936f102b4eb3305e521",
    "lib/libc/mingw/complex/casinh.def.h": "57b294693d51a84bb97735ccc2a71ef07e22d8bd580f7ef2049bab57298a29f5",
    "lib/libc/mingw/complex/casinl.c": "339995e2eebcb39df31c7286778e40ca3f132b4e5dba08838bd22ac157f45712",
    "lib/libc/mingw/complex/catan.c": "27f029e893740ce113b56c48b50ecda0ede07b21aa3276433532269af5c5d294",
    "lib/libc/mingw/complex/catan.def.h": "b27a0106291811333ce2a98242f1fa87082cb047c4ac17738ca1bc0090f654c6",
    "lib/libc/mingw/complex/catanf.c": "230d1d6fb0960c48f5f6aff723c8c583893dfb3a03369634ea097dfaea626c9e",
    "lib/libc/mingw/complex/catanh.def.h": "2544e52550229151e65a109407c6a0d3a6903ebae90eb62564371ca6c756295f",
    "lib/libc/mingw/complex/catanl.c": "fb9f42baef27c35504533b6d627562f4bedca27d24c4593d1f2acf878d5399fc",
    "lib/libc/mingw/complex/ccos.c": "b323fa7fddee36ee1200bbb9abeadcbce129d9e623bd0c0beb7504caf3c6b5c3",
    "lib/libc/mingw/complex/ccos.def.h": "303fcc3477512f460d2bdd61f1c1f533d659153105868adab3dd705a3a69e07a",
    "lib/libc/mingw/complex/ccosf.c": "cb56926d36b7935a0bd297645432b42e82498642f42b92a07aec191bb5356b55",
    "lib/libc/mingw/complex/ccosh.def.h": "c9bdaa1e0fe5baafd114445452ff4d8268a36f1c9ebe0409cd55cefe38a8fa36",
    "lib/libc/mingw/complex/ccosl.c": "3acc861f52fa167d0c37b21e339c517b7596acc2ec158b089488b241e6160ac4",
    "lib/libc/mingw/complex/cexp.c": "4a98dfd14651bacf638f3fb01efe6320fa9c44337258488397e32cb928767d75",
    "lib/libc/mingw/complex/cexp.def.h": "498ab8b12c00e2c57507c81a136c9e058cb49d362b943e97ff6b3558877255a0",
    "lib/libc/mingw/complex/cexpf.c": "94ccf50e563a7e25b9a0f5cd5bf899e138ee7145d9726b6f7c11d337bdf3e641",
    "lib/libc/mingw/complex/cexpl.c": "baae4f641ac912194bf37b99b2ba11746da9e8970ff5350e12f9131f1b26c1b0",
    "lib/libc/mingw/complex/cimag.c": "d806fe6766d83dfcb11c47d43f6058200a8cfbcd796f3243dffbfb5b349b2cbb",
    "lib/libc/mingw/complex/cimag.def.h": "33b4883ce26a1d26ebf7f31cac0988ca5005748f041df87964c420a66c87e806",
    "lib/libc/mingw/complex/cimagf.c": "2159fc08c5faa4373e370d083e1902bcb01445ad5e8fe94bfe54376492d9c759",
    "lib/libc/mingw/complex/cimagl.c": "53854d4edbf79829d82e16bb67184abcf259473a483cd1727eeaef07eb0b6917",
    "lib/libc/mingw/complex/clog.c": "cfd5b0e9294b5761bd980e5cfb5bd69fa5e19d8da67974ebcb9611ad111e7001",
    "lib/libc/mingw/complex/clog.def.h": "b28eff09346616f1e23ad3110741eca112efac46b1250a7e056de2872b1779d7",
    "lib/libc/mingw/complex/clog10.c": "906a4d1b2df313f531f683e9387416f5da40e9e87e1a484a28a49a9671daadd7",
    "lib/libc/mingw/complex/clog10.def.h": "3d21310bca2edc8367640bbae64c4585d21ae7b62e159d8a2414fe5f0a3acbc3",
    "lib/libc/mingw/complex/clog10f.c": "276be43f292094e748846c2db6ea3e94bb1369ece4fceef6393eda067b92a84a",
    "lib/libc/mingw/complex/clog10l.c": "94e6d1daaeb07318f80453c5416f2bf1305e42d0818af823f169df55f865e95b",
    "lib/libc/mingw/complex/clogf.c": "d72bc8756e2d3cd29fc498185dd7ee719d00deeea297991eddca920c20b63e42",
    "lib/libc/mingw/complex/clogl.c": "a30cbdc054235192e5b1522c6ea69e3e55f98f77ec7b2eb185dcf578540353d9",
    "lib/libc/mingw/complex/complex_internal.h": "f94803efc15a8b5f4e8ca131d7201615f457a316805cc91263b87aa817e6c91d",
    "lib/libc/mingw/complex/conj.c": "8996f643ed4b042f104c2052e54cf4f5eb38db23954e21d8f6e5dd23b493433f",
    "lib/libc/mingw/complex/conj.def.h": "2078e11511f0c792702e81b75d065c0276358491e6206b32b0e4b611557fad46",
    "lib/libc/mingw/complex/conjf.c": "9e2f0a2d5f77a29933e5ac26ca3933778a4f9bc2cbdfa826f8f8508292e43bfd",
    "lib/libc/mingw/complex/conjl.c": "d54d4aaeafa3e5af160ce5064addd549f8864403d9e2596ef62c97d9a4897126",
    "lib/libc/mingw/complex/cpow.c": "e6d714d1ac4bfe711d3a41792f7e14587813d606c58ee8f8f73e43e87cc8c279",
    "lib/libc/mingw/complex/cpow.def.h": "9ab2e84bb5bfe04144c2848d6ebc5d99f3b825c50e0d01e2640cc6980163d6aa",
    "lib/libc/mingw/complex/cpowf.c": "b8b3a32e7c3312f6f82b545031e8427009034c6cf0e67ff76379b16a19dbf2e7",
    "lib/libc/mingw/complex/cpowl.c": "f48bb63062c6bf89f212a46932e1aea82fa41d72ed27111c7c31b045abd078e1",
    "lib/libc/mingw/complex/cproj.c": "2ef43d36a62839d57da4feb1b7f852b269b29dfca00778810e7b5ac13c456afa",
    "lib/libc/mingw/complex/cproj.def.h": "8f6b3278868db24cd4ba3d12ae8fec8dbe0482b7e14cc80a8aa9b6816259554f",
    "lib/libc/mingw/complex/cprojf.c": "7e3e7c58b67f5f5c1fa06de16d094190ae9947445f699fd8d2e5670efb44aa9f",
    "lib/libc/mingw/complex/cprojl.c": "86b6bde70da26a86b86feffaa76d87dc2d615e03093b3cc42a8511214030567d",
    "lib/libc/mingw/complex/creal.c": "7172f3508f042d8478d20b902be836ab213d34dfb470418faddcdc457e5bd968",
    "lib/libc/mingw/complex/creal.def.h": "41291bbd9e96e52da3b701ed24822b2565dffafb7ed83d6385112e1432a14fb0",
    "lib/libc/mingw/complex/crealf.c": "82ef12f85c0c972b5897dd954c4ffcbe467df2034a2ca0f61a642c4e08af36e2",
    "lib/libc/mingw/complex/creall.c": "4f9590c58b722265b946b807d2ed1ad98d57b92102549c1fe3fca55ede8e9787",
    "lib/libc/mingw/complex/csin.c": "626ddedb67d620efda95e256ecd61c11fe597266bef9e48fd5952f0d6556a04b",
    "lib/libc/mingw/complex/csin.def.h": "5b9a41559ca4790421a3cdb020fc8e6038168b5a6d63609cd63f7bde246ee38d",
    "lib/libc/mingw/complex/csinf.c": "8749e20d3220329f17d16030f8ee1f7691bbc91ecdf21a7dc3e6806963209c7d",
    "lib/libc/mingw/complex/csinh.def.h": "163c26a0ac6117682dd3a7c545b369ac4035888378ceddf5998eeba49e332c20",
    "lib/libc/mingw/complex/csinl.c": "5a4e4d92d5d6b3432da1f919ea9c8ba25032d4913789c9958b775308e623c963",
    "lib/libc/mingw/complex/csqrt.c": "5f7c560d766c7c2c243ff50fe7f131712e41d5fe0fa6dcae607f2538c8203a7e",
    "lib/libc/mingw/complex/csqrt.def.h": "f8153c1abef12f1c79116237a28084e48c7eb77e549a412dd5bb38540dc66f48",
    "lib/libc/mingw/complex/csqrtf.c": "7cf919915fa88a33a29f2c72f2b646d18d74211a70c19a296121bbb137dd6621",
    "lib/libc/mingw/complex/csqrtl.c": "cc5f54eaa4aa803ef604b280942c6aaa11f99c6ba404392385f58770dc3c92b2",
    "lib/libc/mingw/complex/ctan.c": "f845e1b7932b42602d2c723f2d0d0021c05ccd9a5e9a579e9e057c442866c90b",
    "lib/libc/mingw/complex/ctan.def.h": "cdd00d9cb703dd26cdc72a0f15df16712f9f2ed8542fb1e76fb6dd1868ff9ddd",
    "lib/libc/mingw/complex/ctanf.c": "c8e9f7fe78a322b254be08ad7927180dd9a382877ae1e7e436b019bf3b9be10b",
    "lib/libc/mingw/complex/ctanh.def.h": "2f73a7a98d1ba7b17a7e2cc7b09cd3932858c3e238e994c9b22559ce45b49f68",
    "lib/libc/mingw/complex/ctanl.c": "50339324855c703247c37c930e54bec52169fd4fd6a8daa64cc80bfaaffc2d66",
    "lib/libc/mingw/gdtoa/arithchk.c": "a62ba675cd63127930f42f0f8d6bea45f96552dbabfcc3d6a5e8d15317d81068",
    "lib/libc/mingw/gdtoa/dmisc.c": "e73637f5fe5e171d13ab4ce51671f20af98c2707fe6c3ba4f25c7bcd108e0f85",
    "lib/libc/mingw/gdtoa/dtoa.c": "73e418e633c60bfcaf4e435caabcc5eb9564c220fbc697c8a8e7d8a9a45b1b7e",
    "lib/libc/mingw/gdtoa/g__fmt.c": "a88e1635fff22d637e51e9f3d79fa5224f312a49df5dabe282e895151a003934",
    "lib/libc/mingw/gdtoa/g_dfmt.c": "ccbdd97b3f2a4961e9dd36ee129de34f83fae40ba3e6cfd1f10ecaf7698d12b7",
    "lib/libc/mingw/gdtoa/g_ffmt.c": "d577f8f744dc9d33339da162cd99cd274acd2463ecb8e793d1078850a029b0fb",
    "lib/libc/mingw/gdtoa/g_xfmt.c": "553077c910acbc06ecbdec4a72b06ebe5eb79b1ce01a6819c58257498bccec5d",
    "lib/libc/mingw/gdtoa/gdtoa.c": "09ea9686def889450b16910562c5a884e87eee161c52e6c127d373688aac8559",
    "lib/libc/mingw/gdtoa/gdtoa.h": "9ea503624739483d5a981d426a9b7a74fd2ee2e04599594e74b886d09beb0403",
    "lib/libc/mingw/gdtoa/gdtoaimp.h": "cd4e3796364b4eb9d9c5cf3ff00d3abc8e114102376454bc1d2413183ca3e44d",
    "lib/libc/mingw/gdtoa/gethex.c": "5a0ad56f9131cc773064e22f149759eab64b71b78dc32e5757a6017ef2b37201",
    "lib/libc/mingw/gdtoa/gmisc.c": "7b4327dfc978aacfb950bd4c6970696ccc76ddb7159800a244ef2a0bb593dc5c",
    "lib/libc/mingw/gdtoa/hd_init.c": "57eea9b04616eaf2d50cc1171e645b389b43791762c54baf88180cd927e42d0a",
    "lib/libc/mingw/gdtoa/hexnan.c": "96090e5b971c4d2f102513c4b73c3d381c6ae5c2b7df5b0f0fa8582c72cc4c49",
    "lib/libc/mingw/gdtoa/misc.c": "3d6949ad504d8587923256bb90693587fdf68200eb7fb50dd8f48707f75e52d6",
    "lib/libc/mingw/gdtoa/qnan.c": "b02e85263d4038ec49a64208e232b87960e01cb03c5cc612f1946fe9d63a730c",
    "lib/libc/mingw/gdtoa/smisc.c": "6a7a15fd39207db7d47552da093a9b9b6dc012995bbf9cd2a8be03010972cbbb",
    "lib/libc/mingw/gdtoa/strtodg.c": "8d2b5adcd5460558f2e1e8ab559322b7426beef13a39feb1c6527357a8f2f0e7",
    "lib/libc/mingw/gdtoa/strtodnrp.c": "6ba3af87fadffcf6f194ec0e6c8b83c9193151d002adbd1c08db14ef29bb64dd",
    "lib/libc/mingw/gdtoa/strtof.c": "dd13fce1c569b0f6eba0f39600129efa1b3f20e30fa56037feb71fa085483b39",
    "lib/libc/mingw/gdtoa/strtopx.c": "f20619ead1e7714d6b363fa065e284ee155f2a0e8bfba050b788db2c58153e3d",
    "lib/libc/mingw/gdtoa/sum.c": "31850a02ddf36e48f7e33e0b4b822061b3759f9bf2bc5371dc360f4526d46e34",
    "lib/libc/mingw/gdtoa/ulp.c": "1799e3bf9a074e27075fd1fc2e36e5cc68b029a9e765c6f11465f103e44e36d5",
    "lib/libc/mingw/libsrc/amstrmid.c": "8fb225a7c61e6aa4c22b3818fd20c68055079fe48cbc3a08c107efa6d064cb42",
    "lib/libc/mingw/libsrc/dxguid.c": "5f582db572aff69626b2690166158c75e20537abe3f240c05c20a979c90e05d8",
    "lib/libc/mingw/libsrc/strmiids.c": "8e12f756d376da95b3b6c1b60fdd512ab363bc0f93c4da11544547153abf26f0",
    "lib/libc/mingw/libsrc/uuid.c": "eff7620da577336474b8d5c7f43bb5933b200a7669ebb75b57a9b0574e1c66d3",
    "lib/libc/mingw/libsrc/wia-uuid.c": "f62c4939dd62e7f2778c9450440ce6bf762dc6d284ed0a1b1addec47f0fe8cc0",
    "lib/libc/mingw/libsrc/wmcodecdspuuid.c": "b5e3504208ce4efe7cc6b550371bd365db863e9630ecce94d87e39ee358d2ee0",
    "lib/libc/mingw/math/cephes_mconf.h": "3b8bebd3f273b0ffc2cc77d5ffab8508f6648c8ee0a244105b31b843c5ee2148",
    "lib/libc/mingw/math/erfl.c": "254bf4ddbe3e8b0ddbb2571528c9d096dae89a2b8fd969031d886ac2335f7744",
    "lib/libc/mingw/math/hypotl.c": "30d42b33d9aa545f949d087a2b4ee1e648bece0f94adb4b9166c94c4c1c74707",
    "lib/libc/mingw/math/powi.c": "032dd6d8b26bcdb53ca5e597263e2997cbc77bbda7a37933b274535ee289bef8",
    "lib/libc/mingw/math/powi.def.h": "6f3ee7ed278f788d7cfc57246f35a62521e62383818097a7fd6eeef8dfffb54b",
    "lib/libc/mingw/math/powif.c": "396789d1f71d6985e18d5880f2ad4c944fcea77cd216a2bb55c9e89646a4719c",
    "lib/libc/mingw/math/powil.c": "078ed077864db75a102ec94247ee08f2c3663bdcdf001a3e3d2d872c6b386eda",
    "lib/libc/mingw/math/signgam.c": "9ea658d07a1764fa0099feeed3f2aa1a897a8de379431bb65402f968369f13be",
    "lib/libc/mingw/math/sqrt.def.h": "b6b67a257ce51f3a5120d23eac36a9f5dbbc2dc24b73a18784ad3142a11dc3a6",
    "lib/libc/mingw/math/sqrtl.c": "337b35ca310bf0a7c9c4a077d99970de24e67ce557dd58b5cf5da9c8c6460f3d",
    "lib/libc/mingw/math/x86/acosh.def.h": "1dc060d9ffb35554785ff0b473aac1fa51e3c43a82a1db4bdfc2dd36d0a09452",
    "lib/libc/mingw/math/x86/acoshl.c": "a3ee67a9ba7de5b8780bce0750b8c2b87790a2da3381840682c3a965dfab75e9",
    "lib/libc/mingw/math/x86/cos.def.h": "67e7753e88e92eec58df17e6ba55fd483dd14296b83359507137691665b1ddc5",
    "lib/libc/mingw/math/x86/cosl.c": "43088752f1094b6602ed6c251cb0b36025c64a5e9674c4e583f7b7507e37684e",
    "lib/libc/mingw/math/x86/exp.def.h": "506dda852cb960f468f1e8dc019590a4d88e84849d6a48843aff70c74e487f1c",
    "lib/libc/mingw/math/x86/expl.c": "16f2c49e0c0fb9ccf118e8dfcc7be7ec33f2f291a131e4cd74b0d41c6faa3b28",
    "lib/libc/mingw/math/x86/expm1.def.h": "78678ce7fff2d84ce30a9f009f8930ae876c5c6e7c781ff8fc17d76125f12dff",
    "lib/libc/mingw/math/x86/expm1l.c": "092be54983a8b6bfa3409cc2c9076305738e7340d53a19825bcb60ccb794f82c",
    "lib/libc/mingw/math/x86/log.def.h": "0d1af664faa862eeea187d6dc5063a29f8857cfaf566db4c929ffdad86c0fa1b",
    "lib/libc/mingw/math/x86/logl.c": "0d93a4db468bf0761aad4cfb8a3bc5c67361cd8ecbd934a990d5a84b7016e0cc",
    "lib/libc/mingw/math/x86/pow.def.h": "de8bc57139e84ca57557e4ff1efd4976f0b14bb2d73a1d03821f017663b264da",
    "lib/libc/mingw/math/x86/powl.c": "57ed85a0b78ed6b4a54a41f1ca76a82352b6c2cad0b83c3d6681cec010a0198d",
    "lib/libc/mingw/math/x86/sin.def.h": "f79b129dbc467d846c2975d5a645a86d6503f7f2869386b9e4d9024106c96231",
    "lib/libc/mingw/math/x86/sinl.c": "e9b8d8f18a7fe925c6d1324939fa6ff2cc5e31b309ffe66143f9db6bafe82592",
    "lib/libc/mingw/misc/getopt.c": "f8f745fbf29c8e2e2460e11b6f5e26544f560886f54993be4530315ae944ad6a",
    "lib/libc/mingw/stdio/mingw_fprintf.c": "c19ffaac9e0ee6056bf4cd0316d021596b37ac800d04dd187b01db01533d839e",
    "lib/libc/mingw/stdio/mingw_pformat.c": "5db598e84cfd0ac04f927495e809d8a54e06f51eefa449ac0a96f7bf3f3462f0",
    "lib/libc/mingw/stdio/mingw_pformat.h": "24a351f16f4b7a3a70a3daa244cf8c9703ebafdd284d5894ef4674ad0547b968",
    "lib/libc/mingw/stdio/mingw_printf.c": "97aedc9156f65c9f637c3e7fd3802fb4d851d729a6234f680e6a9cfad5d7525b",
    "lib/libc/mingw/stdio/mingw_sformat.c": "c1bb49e520f4477433cc48b934caf7ceabd954aa5c33d7451541986132709815",
    "lib/libc/mingw/stdio/mingw_sformat.h": "3bbfce7c097c95e405162b99d76b60d8cd6105630e4f94dca726edc74c8ddb10",
    "lib/libc/mingw/stdio/mingw_snprintf.c": "c88243e00668ad3b1f47786dff02677708a9ac0748c190737836236f4bf15195",
    "lib/libc/mingw/stdio/mingw_sprintf.c": "dc981bcf60b5c488a8bcef962c3208fc403b3e885fa9cab2a0345d341d7bca0e",
    "lib/libc/mingw/stdio/mingw_swformat.c": "dcae5b6b1affaf81026498e55ea905ffa82181916123200f54fe98c9ad93356d",
    "lib/libc/mingw/stdio/mingw_swformat.h": "9257cee49d49bcfd3be3f64d68dc931fd9bf82dca89e963b7f94f24dde61985d",
    "lib/libc/mingw/stdio/mingw_vfprintf.c": "e1aad22ed6191e55596c4b06316f5d3396f0a8ef2551fd9bb5f04e07ee5b8846",
    "lib/libc/mingw/stdio/mingw_vprintf.c": "bf70af21689f82623f4d0e41d38c8eccf36e90d2d8107b11ed9ae3aef906535c",
    "lib/libc/mingw/stdio/mingw_vsnprintf.c": "eee700d2671d32699e7c9465dfc5a0ff45b30c8e9d30bb2e57d0112680ab3d81",
    "lib/libc/mingw/stdio/mingw_vsprintf.c": "6e3045a676a31d321308ffbe787f1f46233620cd89cb49af588956fa874a8b9f",
    "lib/libc/mingw/stdio/strtok_r.c": "0e488c63ac9422de85785936b37333218bee701eb549460948b46a1b0b29f73e",
    "lib/libc/musl/COPYRIGHT": "f9bc4423732350eb0b3f7ed7e91d530298476f8fec0c6c427a1c04ade22655af",
    "lib/libcxx/include/__atomic/atomic_ref.h": "c30a96f2d09e1ec3ca4d72f9e0275df978eaad87a30d9661e9a2d28e21013a54",
    "lib/libcxx/src/include/ryu/common.h": "2da6fba68b22b90bae35b8e608be65f123b0363b0dbaa2f39c3e94033886fcbb",
    "lib/libcxx/src/include/ryu/d2fixed.h": "eb44884fccbbfc39e21d9744fae1edc7f2cd2f1a2c59dacf2ac81cf4d62f6a3f",
    "lib/libcxx/src/include/ryu/d2fixed_full_table.h": "b68007164e979c0cca68b19f52057065b412395d819c9900810e1729f1991726",
    "lib/libcxx/src/include/ryu/d2s.h": "46fad5fe88cd9a9986ed4a9c8bad0c302b4f3076cebd731bad14fa4a7714a566",
    "lib/libcxx/src/include/ryu/d2s_full_table.h": "50206d8a5d1d9f05f0041a79f450490e88251961dd8c0df93106cbf67f4fae96",
    "lib/libcxx/src/include/ryu/d2s_intrinsics.h": "5fdbfa56dfeb2fd5f445111bf6cb9cc5410e309220043fdc8c8f20450b27f3bb",
    "lib/libcxx/src/include/ryu/digit_table.h": "b9e50c0b5506de9d104fbae85272bf9e3b1987df840d3ece5d566c5921e76ec2",
    "lib/libcxx/src/include/ryu/f2s.h": "0685f0962c4121afa0f99603484d73dfccbadc54348fe8919d87f6242107471b",
    "lib/libcxx/src/include/ryu/ryu.h": "f2ee014117048b62d243898821b75d37f65a59688d3c929734632a147f2dba6f",
    "lib/libunwind/src/dwarf2.h": "e10d240e2f19de7121a8afaf3d4841a65936723e69d636f7e3241e14802d0bfc",
    "lib/std/crypto/ff.zig": "882ea00b1a7b3ff5ec89753ee12d5c1c47af2aeacd33ab058ef802a95cb56419",
    "lib/std/math/log10.zig": "70752ae088a8daf33b9e9943feb92c367545de4000eeb594a45ac60e5803beac",
    "lib/std/math/log2.zig": "ac08bfa3bcbab581e26c8cbdb71505bb1734e9d0500610abd518f8704aa0c1ed",
    "lib/std/math/pow.zig": "5df36194e30a115dac017fbfff11eacc5ed7b44fe9e39404afe9c3bd30829591",
    "lib/std/math/powi.zig": "81931a13d057ec60b7f91bac57b4bc6d23d8fa85884be610ad17c97232b55ff3",
    "lib/std/sort/block.zig": "5b1f03da9f0ee66c3f19117b202c63eef94b83afdd6faf51de9e32b6508ae147",
}

NOTICES = {
    "licenses/mingw-w64-widl.txt": "53b329c6786982d99d7c5dee71491f3b45b7e1a0a5c9c137188c40ae85d8c27f",
    "licenses/zig-0.15.2-z3-header-notices.txt": "0f1717ddaa307713af1d09792586a19d8cb87d2ce8a5c1df08106d48a2395ea1",
    "licenses/z3-windows-source.txt": "2c90791d4397261e25658fb2ad0bc7c98b292606e55f2cc816f431f38b224d3b",
    "licenses/z3.txt": "59b1d689083906ea906f5e02b4a9cca54988760ee1c8836442d096ae0fdde567",
    "licenses/zig.txt": "5c537d6853e005298a285d508cff9ac7192cea23576c840d485b2b586a7ff177",
    "licenses/mingw-w64.txt": "99a69660981156c21336fdb5661f89341b013c94e4bf9e1c7467b4745718397f",
    "licenses/zig-libcxx.txt": "539dd7aed86e8a4f12cbdd0e6c50c189c7d74847e4fecc64ce2c6ee3a01da38b",
    "licenses/zig-libcxxabi.txt": "e2b35be49f7284a45b7baca8fc7b3ab7440e7902392b2528a457816b5bb2a15c",
    "licenses/zig-libunwind.txt": "b5efebcaca80879234098e52d1725e6d9eb8fb96a19fce625d39184b705f7b6d",
    "licenses/zig-mingw-pthread.txt": "7eb3b65bee30a44d64e8773d22c852b0d006b48d84e23efa79c09c4d41d679d5",
    "licenses/zig-mingw-stdarg.txt": "2ada156707ddee3ab5bc5791f3843a3433cd1704b28b6d0bb9b596091fdbce39",
    "licenses/zig-libcxx-unicode.txt": "c9d56d2e6aad661aae3f9e9a15cc3f305e23343e4eb1fdd6b62f6ffa3cc25899",
    "licenses/zig-libcxx-ryu.txt": "416355e159741478a5cb090bbdf108b52d15c3f909a36644a196af520cdaba9e",
    "licenses/zig-windows-runtime.txt": "0119dc20d161fdc1510023a59c9b14a8fdc262497ebcd01e175659b55edbbd98",
}


def verify_runtime_headers(zig_root, runtime):
    groups = {}
    for name, expected in sorted(RUNTIME_HEADERS.items()):
        data = (zig_root / name).read_bytes()
        if hashlib.sha256(data).hexdigest() != expected:
            raise RuntimeError(f"Unexpected runtime header: {name}")
        match = re.search(rb"/\*.*?\*/", data, re.S)
        if not match:
            raise RuntimeError(f"Missing runtime header notice: {name}")
        block = b"\n".join(line.rstrip(b" \t") for line in match[0].split(b"\n"))
        groups.setdefault(block, []).append(name)
    if runtime.count(b"Runtime headers:\n") != len(groups):
        raise RuntimeError("Unexpected runtime header notice groups")
    for block, names in groups.items():
        paths = "".join(f" - {name}\n" for name in names)
        if runtime.count(b"Runtime headers:\n" + paths.encode() + b"\n" + block + b"\n") != 1:
            raise RuntimeError(f"Incorrect runtime header attribution: {names[0]}")


def verify_mingw_runtime(zig_root, runtime):
    pins = json.loads(pathlib.Path(__file__).with_name("z3-link-audit-pins.json").read_bytes())
    files = {k: v for k, v in pins["sources"].items() if k.startswith("libc/mingw/")}
    encoded = json.dumps(files, sort_keys=True, separators=(",", ":")).encode()
    if hashlib.sha256(encoded).hexdigest() != "ec6aacdbe0f56f2700fd1802be63a070f569c9187d89afdd0293c08dd1634080":
        raise RuntimeError("Unexpected MinGW runtime source inventory")
    sections = runtime.split(b"\nSource files:\n")[1:]
    groups = {}
    for name, spec in sorted(files.items()):
        data = (zig_root / "lib" / name).read_bytes()
        if len(data) != spec["bytes"] or hashlib.sha256(data).hexdigest() != spec["sha256"]:
            raise RuntimeError(f"Unexpected MinGW runtime source: {name}")
        if name in {"libc/mingw/crt/cinitexe.c", "libc/mingw/misc/mingw_matherr.c"}:
            continue
        count = {"mingw_wcstold.c": 3, "wcstof.c": 2, "wcstoimax.c": 2, "wcstoumax.c": 2}.get(
            pathlib.Path(name).name, 1)
        blocks = re.findall(rb"/\*.*?\*/", data, re.S)[:count]
        if len(blocks) != count:
            raise RuntimeError(f"Missing source comments: {name}")
        for block in blocks:
            if name.startswith("libc/mingw/gdtoa/"):
                # The original supplement uses its own decorative asterisk lines.
                body = block.split(b"\n", 1)[1].rsplit(b"\n", 1)[0]
                label = f" - lib/{name}\n".encode()
                if sum(label in section and body in section for section in sections) != 1:
                    raise RuntimeError(f"Missing gdtoa attribution: {name}")
            else:
                groups.setdefault(block, []).append(name)
    if len(groups) != 8:
        raise RuntimeError("Unexpected MinGW attribution groups")
    for block, names in groups.items():
        paths = "".join(f" - lib/{name}\n" for name in names)
        if runtime.count(b"Source files:\n" + paths.encode() + b"\n" + block + b"\n") != 1:
            raise RuntimeError(f"Missing or duplicate MinGW attribution: {names[0]}")
    return {"lib/" + name for name in files}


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
    repository = pathlib.Path(__file__).resolve().parent.parent
    verify_notices(repository)
    runtime = (repository / "licenses/zig-windows-runtime.txt").read_bytes()
    verify_runtime_headers(zig_root, runtime)
    mingw = verify_mingw_runtime(zig_root, runtime)
    print(f"Verified {len(SOURCES.keys() | mingw)} Zig 0.15.2 source files and {len(NOTICES)} complete notices")


if __name__ == "__main__":
    main()
