From caesium Require Export notation.
From caesium Require Import tactics.
From refinedc.typing Require Import annotations.
Set Default Proof Using "Type".

(* Generated from [c/src/vm_cofix.c]. *)
Section code.
  Definition file_0 : string := "/Users/bgregoir/gitolite/vmc/_opam/lib/refinedc/include/refinedc.h".
  Definition file_1 : string := "c/src/vm_cofix.c".
  Definition loc_2 : location_info := LocationInfo file_0 141 2 141 47.
  Definition loc_3 : location_info := LocationInfo file_0 141 9 141 46.
  Definition loc_4 : location_info := LocationInfo file_0 141 9 141 32.
  Definition loc_5 : location_info := LocationInfo file_0 141 33 141 37.
  Definition loc_6 : location_info := LocationInfo file_0 141 33 141 37.
  Definition loc_7 : location_info := LocationInfo file_0 141 39 141 45.
  Definition loc_8 : location_info := LocationInfo file_0 141 39 141 45.
  Definition loc_11 : location_info := LocationInfo file_1 1066 40 1067 32.
  Definition loc_12 : location_info := LocationInfo file_1 1068 8 1068 67.
  Definition loc_13 : location_info := LocationInfo file_1 1069 8 1069 18.
  Definition loc_14 : location_info := LocationInfo file_1 1069 19 1069 29.
  Definition loc_15 : location_info := LocationInfo file_1 1069 19 1069 26.
  Definition loc_16 : location_info := LocationInfo file_1 1069 20 1069 21.
  Definition loc_17 : location_info := LocationInfo file_1 1069 20 1069 21.
  Definition loc_18 : location_info := LocationInfo file_1 1069 8 1069 15.
  Definition loc_19 : location_info := LocationInfo file_1 1069 9 1069 10.
  Definition loc_20 : location_info := LocationInfo file_1 1069 9 1069 10.
  Definition loc_21 : location_info := LocationInfo file_1 1068 8 1068 19.
  Definition loc_22 : location_info := LocationInfo file_1 1068 8 1068 19.
  Definition loc_23 : location_info := LocationInfo file_1 1068 20 1068 56.
  Definition loc_24 : location_info := LocationInfo file_1 1068 21 1068 56.
  Definition loc_25 : location_info := LocationInfo file_1 1068 21 1068 56.
  Definition loc_26 : location_info := LocationInfo file_1 1068 22 1068 44.
  Definition loc_27 : location_info := LocationInfo file_1 1068 32 1068 43.
  Definition loc_28 : location_info := LocationInfo file_1 1068 32 1068 43.
  Definition loc_29 : location_info := LocationInfo file_1 1068 34 1068 35.
  Definition loc_30 : location_info := LocationInfo file_1 1068 34 1068 35.
  Definition loc_31 : location_info := LocationInfo file_1 1068 46 1068 54.
  Definition loc_32 : location_info := LocationInfo file_1 1068 46 1068 54.
  Definition loc_33 : location_info := LocationInfo file_1 1068 47 1068 54.
  Definition loc_34 : location_info := LocationInfo file_1 1068 47 1068 54.
  Definition loc_35 : location_info := LocationInfo file_1 1068 48 1068 49.
  Definition loc_36 : location_info := LocationInfo file_1 1068 48 1068 49.
  Definition loc_37 : location_info := LocationInfo file_1 1068 57 1068 65.
  Definition loc_38 : location_info := LocationInfo file_1 1068 57 1068 65.
  Definition loc_39 : location_info := LocationInfo file_1 1068 58 1068 65.
  Definition loc_40 : location_info := LocationInfo file_1 1068 58 1068 65.
  Definition loc_41 : location_info := LocationInfo file_1 1068 59 1068 60.
  Definition loc_42 : location_info := LocationInfo file_1 1068 59 1068 60.
  Definition loc_45 : location_info := LocationInfo file_1 1076 10 1076 50.
  Definition loc_46 : location_info := LocationInfo file_1 1078 10 1078 59.
  Definition loc_47 : location_info := LocationInfo file_1 1079 10 1079 78.
  Definition loc_48 : location_info := LocationInfo file_1 1080 10 1080 78.
  Definition loc_49 : location_info := LocationInfo file_1 1082 10 1082 32.
  Definition loc_50 : location_info := LocationInfo file_1 1083 10 1083 31.
  Definition loc_51 : location_info := LocationInfo file_1 1083 10 1083 18.
  Definition loc_52 : location_info := LocationInfo file_1 1083 11 1083 18.
  Definition loc_53 : location_info := LocationInfo file_1 1083 11 1083 18.
  Definition loc_54 : location_info := LocationInfo file_1 1083 12 1083 13.
  Definition loc_55 : location_info := LocationInfo file_1 1083 12 1083 13.
  Definition loc_56 : location_info := LocationInfo file_1 1083 21 1083 30.
  Definition loc_57 : location_info := LocationInfo file_1 1083 21 1083 30.
  Definition loc_58 : location_info := LocationInfo file_1 1083 22 1083 23.
  Definition loc_59 : location_info := LocationInfo file_1 1083 22 1083 23.
  Definition loc_60 : location_info := LocationInfo file_1 1082 10 1082 17.
  Definition loc_61 : location_info := LocationInfo file_1 1082 11 1082 12.
  Definition loc_62 : location_info := LocationInfo file_1 1082 11 1082 12.
  Definition loc_63 : location_info := LocationInfo file_1 1082 20 1082 31.
  Definition loc_64 : location_info := LocationInfo file_1 1082 20 1082 27.
  Definition loc_65 : location_info := LocationInfo file_1 1082 20 1082 27.
  Definition loc_66 : location_info := LocationInfo file_1 1082 21 1082 22.
  Definition loc_67 : location_info := LocationInfo file_1 1082 21 1082 22.
  Definition loc_68 : location_info := LocationInfo file_1 1082 30 1082 31.
  Definition loc_69 : location_info := LocationInfo file_1 1080 10 1080 38.
  Definition loc_70 : location_info := LocationInfo file_1 1080 10 1080 38.
  Definition loc_71 : location_info := LocationInfo file_1 1080 11 1080 33.
  Definition loc_72 : location_info := LocationInfo file_1 1080 21 1080 32.
  Definition loc_73 : location_info := LocationInfo file_1 1080 21 1080 32.
  Definition loc_74 : location_info := LocationInfo file_1 1080 23 1080 24.
  Definition loc_75 : location_info := LocationInfo file_1 1080 23 1080 24.
  Definition loc_76 : location_info := LocationInfo file_1 1080 35 1080 36.
  Definition loc_77 : location_info := LocationInfo file_1 1080 41 1080 77.
  Definition loc_78 : location_info := LocationInfo file_1 1080 42 1080 72.
  Definition loc_79 : location_info := LocationInfo file_1 1080 51 1080 72.
  Definition loc_80 : location_info := LocationInfo file_1 1080 53 1080 65.
  Definition loc_81 : location_info := LocationInfo file_1 1080 62 1080 65.
  Definition loc_82 : location_info := LocationInfo file_1 1080 69 1080 70.
  Definition loc_83 : location_info := LocationInfo file_1 1080 75 1080 76.
  Definition loc_84 : location_info := LocationInfo file_1 1079 10 1079 38.
  Definition loc_85 : location_info := LocationInfo file_1 1079 10 1079 38.
  Definition loc_86 : location_info := LocationInfo file_1 1079 11 1079 33.
  Definition loc_87 : location_info := LocationInfo file_1 1079 21 1079 32.
  Definition loc_88 : location_info := LocationInfo file_1 1079 21 1079 32.
  Definition loc_89 : location_info := LocationInfo file_1 1079 23 1079 24.
  Definition loc_90 : location_info := LocationInfo file_1 1079 23 1079 24.
  Definition loc_91 : location_info := LocationInfo file_1 1079 35 1079 36.
  Definition loc_92 : location_info := LocationInfo file_1 1079 41 1079 77.
  Definition loc_93 : location_info := LocationInfo file_1 1079 42 1079 72.
  Definition loc_94 : location_info := LocationInfo file_1 1079 51 1079 72.
  Definition loc_95 : location_info := LocationInfo file_1 1079 53 1079 65.
  Definition loc_96 : location_info := LocationInfo file_1 1079 62 1079 65.
  Definition loc_97 : location_info := LocationInfo file_1 1079 69 1079 70.
  Definition loc_98 : location_info := LocationInfo file_1 1079 75 1079 76.
  Definition loc_99 : location_info := LocationInfo file_1 1078 10 1078 38.
  Definition loc_100 : location_info := LocationInfo file_1 1078 10 1078 38.
  Definition loc_101 : location_info := LocationInfo file_1 1078 11 1078 33.
  Definition loc_102 : location_info := LocationInfo file_1 1078 21 1078 32.
  Definition loc_103 : location_info := LocationInfo file_1 1078 21 1078 32.
  Definition loc_104 : location_info := LocationInfo file_1 1078 23 1078 24.
  Definition loc_105 : location_info := LocationInfo file_1 1078 23 1078 24.
  Definition loc_106 : location_info := LocationInfo file_1 1078 35 1078 36.
  Definition loc_107 : location_info := LocationInfo file_1 1078 41 1078 58.
  Definition loc_108 : location_info := LocationInfo file_1 1078 48 1078 58.
  Definition loc_109 : location_info := LocationInfo file_1 1078 48 1078 58.
  Definition loc_110 : location_info := LocationInfo file_1 1076 10 1076 19.
  Definition loc_111 : location_info := LocationInfo file_1 1076 11 1076 12.
  Definition loc_112 : location_info := LocationInfo file_1 1076 11 1076 12.
  Definition loc_113 : location_info := LocationInfo file_1 1076 22 1076 49.
  Definition loc_114 : location_info := LocationInfo file_1 1076 22 1076 38.
  Definition loc_115 : location_info := LocationInfo file_1 1076 22 1076 38.
  Definition loc_116 : location_info := LocationInfo file_1 1076 39 1076 40.
  Definition loc_117 : location_info := LocationInfo file_1 1076 39 1076 40.
  Definition loc_118 : location_info := LocationInfo file_1 1076 42 1076 43.
  Definition loc_119 : location_info := LocationInfo file_1 1076 45 1076 48.
  Definition loc_122 : location_info := LocationInfo file_1 1089 8 1089 14.
  Definition loc_123 : location_info := LocationInfo file_1 1101 8 1103 9.
  Definition loc_124 : location_info := LocationInfo file_1 1101 12 1101 15.
  Definition loc_125 : location_info := LocationInfo file_1 1101 8 1103 9.
  Definition loc_126 : location_info := LocationInfo file_1 1101 33 1103 9.
  Definition loc_127 : location_info := LocationInfo file_1 1102 10 1102 36.
  Definition loc_128 : location_info := LocationInfo file_1 1101 8 1103 9.
  Definition loc_129 : location_info := LocationInfo file_1 1101 28 1101 31.
  Definition loc_130 : location_info := LocationInfo file_1 1101 28 1101 29.
  Definition loc_131 : location_info := LocationInfo file_1 1102 10 1102 32.
  Definition loc_132 : location_info := LocationInfo file_1 1102 10 1102 32.
  Definition loc_133 : location_info := LocationInfo file_1 1102 33 1102 34.
  Definition loc_134 : location_info := LocationInfo file_1 1102 33 1102 34.
  Definition loc_135 : location_info := LocationInfo file_1 1101 17 1101 26.
  Definition loc_136 : location_info := LocationInfo file_1 1101 17 1101 18.
  Definition loc_137 : location_info := LocationInfo file_1 1101 17 1101 18.
  Definition loc_138 : location_info := LocationInfo file_1 1101 21 1101 26.
  Definition loc_139 : location_info := LocationInfo file_1 1101 21 1101 26.
  Definition loc_140 : location_info := LocationInfo file_1 1101 12 1101 13.
  Definition loc_141 : location_info := LocationInfo file_1 1101 14 1101 15.
  Definition loc_144 : location_info := LocationInfo file_1 1110 12 1110 18.
  Definition loc_145 : location_info := LocationInfo file_1 1112 12 1112 55.
  Definition loc_146 : location_info := LocationInfo file_1 1123 12 1123 86.
  Definition loc_147 : location_info := LocationInfo file_1 1123 17 1123 22.
  Definition loc_148 : location_info := LocationInfo file_1 1123 12 1123 86.
  Definition loc_149 : location_info := LocationInfo file_1 1125 12 1125 65.
  Definition loc_150 : location_info := LocationInfo file_1 1136 12 1136 103.
  Definition loc_151 : location_info := LocationInfo file_1 1136 17 1136 30.
  Definition loc_152 : location_info := LocationInfo file_1 1136 12 1136 103.
  Definition loc_153 : location_info := LocationInfo file_1 1136 12 1136 103.
  Definition loc_154 : location_info := LocationInfo file_1 1136 57 1136 103.
  Definition loc_155 : location_info := LocationInfo file_1 1136 12 1136 103.
  Definition loc_156 : location_info := LocationInfo file_1 1136 52 1136 55.
  Definition loc_157 : location_info := LocationInfo file_1 1136 54 1136 55.
  Definition loc_158 : location_info := LocationInfo file_1 1136 52 1136 55.
  Definition loc_159 : location_info := LocationInfo file_1 1136 52 1136 55.
  Definition loc_160 : location_info := LocationInfo file_1 1136 54 1136 55.
  Definition loc_162 : location_info := LocationInfo file_1 1136 57 1136 89.
  Definition loc_163 : location_info := LocationInfo file_1 1136 57 1136 89.
  Definition loc_164 : location_info := LocationInfo file_1 1136 58 1136 80.
  Definition loc_165 : location_info := LocationInfo file_1 1136 68 1136 79.
  Definition loc_166 : location_info := LocationInfo file_1 1136 68 1136 79.
  Definition loc_167 : location_info := LocationInfo file_1 1136 70 1136 71.
  Definition loc_168 : location_info := LocationInfo file_1 1136 70 1136 71.
  Definition loc_169 : location_info := LocationInfo file_1 1136 82 1136 87.
  Definition loc_170 : location_info := LocationInfo file_1 1136 82 1136 83.
  Definition loc_171 : location_info := LocationInfo file_1 1136 82 1136 83.
  Definition loc_172 : location_info := LocationInfo file_1 1136 86 1136 87.
  Definition loc_173 : location_info := LocationInfo file_1 1136 92 1136 102.
  Definition loc_174 : location_info := LocationInfo file_1 1136 92 1136 102.
  Definition loc_175 : location_info := LocationInfo file_1 1136 92 1136 102.
  Definition loc_176 : location_info := LocationInfo file_1 1136 92 1136 99.
  Definition loc_177 : location_info := LocationInfo file_1 1136 92 1136 99.
  Definition loc_178 : location_info := LocationInfo file_1 1136 93 1136 94.
  Definition loc_179 : location_info := LocationInfo file_1 1136 93 1136 94.
  Definition loc_180 : location_info := LocationInfo file_1 1136 100 1136 101.
  Definition loc_181 : location_info := LocationInfo file_1 1136 100 1136 101.
  Definition loc_182 : location_info := LocationInfo file_1 1136 32 1136 50.
  Definition loc_183 : location_info := LocationInfo file_1 1136 32 1136 33.
  Definition loc_184 : location_info := LocationInfo file_1 1136 32 1136 33.
  Definition loc_185 : location_info := LocationInfo file_1 1136 37 1136 50.
  Definition loc_186 : location_info := LocationInfo file_1 1136 37 1136 42.
  Definition loc_187 : location_info := LocationInfo file_1 1136 37 1136 42.
  Definition loc_188 : location_info := LocationInfo file_1 1136 45 1136 50.
  Definition loc_189 : location_info := LocationInfo file_1 1136 45 1136 50.
  Definition loc_190 : location_info := LocationInfo file_1 1136 17 1136 18.
  Definition loc_191 : location_info := LocationInfo file_1 1136 21 1136 30.
  Definition loc_192 : location_info := LocationInfo file_1 1136 21 1136 26.
  Definition loc_193 : location_info := LocationInfo file_1 1136 21 1136 26.
  Definition loc_194 : location_info := LocationInfo file_1 1136 29 1136 30.
  Definition loc_195 : location_info := LocationInfo file_1 1125 12 1125 47.
  Definition loc_196 : location_info := LocationInfo file_1 1125 12 1125 47.
  Definition loc_197 : location_info := LocationInfo file_1 1125 13 1125 35.
  Definition loc_198 : location_info := LocationInfo file_1 1125 23 1125 34.
  Definition loc_199 : location_info := LocationInfo file_1 1125 23 1125 34.
  Definition loc_200 : location_info := LocationInfo file_1 1125 25 1125 26.
  Definition loc_201 : location_info := LocationInfo file_1 1125 25 1125 26.
  Definition loc_202 : location_info := LocationInfo file_1 1125 37 1125 45.
  Definition loc_203 : location_info := LocationInfo file_1 1125 37 1125 41.
  Definition loc_204 : location_info := LocationInfo file_1 1125 37 1125 41.
  Definition loc_205 : location_info := LocationInfo file_1 1125 44 1125 45.
  Definition loc_206 : location_info := LocationInfo file_1 1125 50 1125 64.
  Definition loc_207 : location_info := LocationInfo file_1 1125 50 1125 64.
  Definition loc_208 : location_info := LocationInfo file_1 1125 50 1125 64.
  Definition loc_209 : location_info := LocationInfo file_1 1125 50 1125 57.
  Definition loc_210 : location_info := LocationInfo file_1 1125 50 1125 57.
  Definition loc_211 : location_info := LocationInfo file_1 1125 51 1125 52.
  Definition loc_212 : location_info := LocationInfo file_1 1125 51 1125 52.
  Definition loc_213 : location_info := LocationInfo file_1 1125 58 1125 63.
  Definition loc_214 : location_info := LocationInfo file_1 1125 58 1125 63.
  Definition loc_215 : location_info := LocationInfo file_1 1123 12 1123 86.
  Definition loc_216 : location_info := LocationInfo file_1 1123 40 1123 86.
  Definition loc_217 : location_info := LocationInfo file_1 1123 12 1123 86.
  Definition loc_218 : location_info := LocationInfo file_1 1123 35 1123 38.
  Definition loc_219 : location_info := LocationInfo file_1 1123 37 1123 38.
  Definition loc_220 : location_info := LocationInfo file_1 1123 35 1123 38.
  Definition loc_221 : location_info := LocationInfo file_1 1123 35 1123 38.
  Definition loc_222 : location_info := LocationInfo file_1 1123 37 1123 38.
  Definition loc_224 : location_info := LocationInfo file_1 1123 40 1123 72.
  Definition loc_225 : location_info := LocationInfo file_1 1123 40 1123 72.
  Definition loc_226 : location_info := LocationInfo file_1 1123 41 1123 63.
  Definition loc_227 : location_info := LocationInfo file_1 1123 51 1123 62.
  Definition loc_228 : location_info := LocationInfo file_1 1123 51 1123 62.
  Definition loc_229 : location_info := LocationInfo file_1 1123 53 1123 54.
  Definition loc_230 : location_info := LocationInfo file_1 1123 53 1123 54.
  Definition loc_231 : location_info := LocationInfo file_1 1123 65 1123 70.
  Definition loc_232 : location_info := LocationInfo file_1 1123 65 1123 66.
  Definition loc_233 : location_info := LocationInfo file_1 1123 65 1123 66.
  Definition loc_234 : location_info := LocationInfo file_1 1123 69 1123 70.
  Definition loc_235 : location_info := LocationInfo file_1 1123 75 1123 85.
  Definition loc_236 : location_info := LocationInfo file_1 1123 75 1123 85.
  Definition loc_237 : location_info := LocationInfo file_1 1123 75 1123 85.
  Definition loc_238 : location_info := LocationInfo file_1 1123 75 1123 82.
  Definition loc_239 : location_info := LocationInfo file_1 1123 75 1123 82.
  Definition loc_240 : location_info := LocationInfo file_1 1123 76 1123 77.
  Definition loc_241 : location_info := LocationInfo file_1 1123 76 1123 77.
  Definition loc_242 : location_info := LocationInfo file_1 1123 83 1123 84.
  Definition loc_243 : location_info := LocationInfo file_1 1123 83 1123 84.
  Definition loc_244 : location_info := LocationInfo file_1 1123 24 1123 33.
  Definition loc_245 : location_info := LocationInfo file_1 1123 24 1123 25.
  Definition loc_246 : location_info := LocationInfo file_1 1123 24 1123 25.
  Definition loc_247 : location_info := LocationInfo file_1 1123 28 1123 33.
  Definition loc_248 : location_info := LocationInfo file_1 1123 28 1123 33.
  Definition loc_249 : location_info := LocationInfo file_1 1123 17 1123 18.
  Definition loc_250 : location_info := LocationInfo file_1 1123 21 1123 22.
  Definition loc_251 : location_info := LocationInfo file_1 1112 12 1112 21.
  Definition loc_252 : location_info := LocationInfo file_1 1112 13 1112 14.
  Definition loc_253 : location_info := LocationInfo file_1 1112 13 1112 14.
  Definition loc_254 : location_info := LocationInfo file_1 1112 24 1112 54.
  Definition loc_255 : location_info := LocationInfo file_1 1112 24 1112 40.
  Definition loc_256 : location_info := LocationInfo file_1 1112 24 1112 40.
  Definition loc_257 : location_info := LocationInfo file_1 1112 41 1112 42.
  Definition loc_258 : location_info := LocationInfo file_1 1112 41 1112 42.
  Definition loc_259 : location_info := LocationInfo file_1 1112 44 1112 48.
  Definition loc_260 : location_info := LocationInfo file_1 1112 44 1112 48.
  Definition loc_261 : location_info := LocationInfo file_1 1112 50 1112 53.
  Definition loc_264 : location_info := LocationInfo file_1 1142 12 1142 18.
  Definition loc_265 : location_info := LocationInfo file_1 1143 12 1143 50.
  Definition loc_266 : location_info := LocationInfo file_1 1154 12 1154 103.
  Definition loc_267 : location_info := LocationInfo file_1 1154 17 1154 22.
  Definition loc_268 : location_info := LocationInfo file_1 1154 12 1154 103.
  Definition loc_269 : location_info := LocationInfo file_1 1156 12 1156 82.
  Definition loc_270 : location_info := LocationInfo file_1 1167 12 1167 120.
  Definition loc_271 : location_info := LocationInfo file_1 1167 17 1167 30.
  Definition loc_272 : location_info := LocationInfo file_1 1167 12 1167 120.
  Definition loc_273 : location_info := LocationInfo file_1 1167 12 1167 120.
  Definition loc_274 : location_info := LocationInfo file_1 1167 57 1167 120.
  Definition loc_275 : location_info := LocationInfo file_1 1167 12 1167 120.
  Definition loc_276 : location_info := LocationInfo file_1 1167 52 1167 55.
  Definition loc_277 : location_info := LocationInfo file_1 1167 54 1167 55.
  Definition loc_278 : location_info := LocationInfo file_1 1167 52 1167 55.
  Definition loc_279 : location_info := LocationInfo file_1 1167 52 1167 55.
  Definition loc_280 : location_info := LocationInfo file_1 1167 54 1167 55.
  Definition loc_282 : location_info := LocationInfo file_1 1167 57 1167 72.
  Definition loc_283 : location_info := LocationInfo file_1 1167 57 1167 72.
  Definition loc_284 : location_info := LocationInfo file_1 1167 73 1167 106.
  Definition loc_285 : location_info := LocationInfo file_1 1167 74 1167 106.
  Definition loc_286 : location_info := LocationInfo file_1 1167 74 1167 106.
  Definition loc_287 : location_info := LocationInfo file_1 1167 75 1167 97.
  Definition loc_288 : location_info := LocationInfo file_1 1167 85 1167 96.
  Definition loc_289 : location_info := LocationInfo file_1 1167 85 1167 96.
  Definition loc_290 : location_info := LocationInfo file_1 1167 87 1167 88.
  Definition loc_291 : location_info := LocationInfo file_1 1167 87 1167 88.
  Definition loc_292 : location_info := LocationInfo file_1 1167 99 1167 104.
  Definition loc_293 : location_info := LocationInfo file_1 1167 99 1167 100.
  Definition loc_294 : location_info := LocationInfo file_1 1167 99 1167 100.
  Definition loc_295 : location_info := LocationInfo file_1 1167 103 1167 104.
  Definition loc_296 : location_info := LocationInfo file_1 1167 108 1167 118.
  Definition loc_297 : location_info := LocationInfo file_1 1167 108 1167 118.
  Definition loc_298 : location_info := LocationInfo file_1 1167 108 1167 118.
  Definition loc_299 : location_info := LocationInfo file_1 1167 108 1167 115.
  Definition loc_300 : location_info := LocationInfo file_1 1167 108 1167 115.
  Definition loc_301 : location_info := LocationInfo file_1 1167 109 1167 110.
  Definition loc_302 : location_info := LocationInfo file_1 1167 109 1167 110.
  Definition loc_303 : location_info := LocationInfo file_1 1167 116 1167 117.
  Definition loc_304 : location_info := LocationInfo file_1 1167 116 1167 117.
  Definition loc_305 : location_info := LocationInfo file_1 1167 32 1167 50.
  Definition loc_306 : location_info := LocationInfo file_1 1167 32 1167 33.
  Definition loc_307 : location_info := LocationInfo file_1 1167 32 1167 33.
  Definition loc_308 : location_info := LocationInfo file_1 1167 37 1167 50.
  Definition loc_309 : location_info := LocationInfo file_1 1167 37 1167 42.
  Definition loc_310 : location_info := LocationInfo file_1 1167 37 1167 42.
  Definition loc_311 : location_info := LocationInfo file_1 1167 45 1167 50.
  Definition loc_312 : location_info := LocationInfo file_1 1167 45 1167 50.
  Definition loc_313 : location_info := LocationInfo file_1 1167 17 1167 18.
  Definition loc_314 : location_info := LocationInfo file_1 1167 21 1167 30.
  Definition loc_315 : location_info := LocationInfo file_1 1167 21 1167 26.
  Definition loc_316 : location_info := LocationInfo file_1 1167 21 1167 26.
  Definition loc_317 : location_info := LocationInfo file_1 1167 29 1167 30.
  Definition loc_318 : location_info := LocationInfo file_1 1156 12 1156 27.
  Definition loc_319 : location_info := LocationInfo file_1 1156 12 1156 27.
  Definition loc_320 : location_info := LocationInfo file_1 1156 28 1156 64.
  Definition loc_321 : location_info := LocationInfo file_1 1156 29 1156 64.
  Definition loc_322 : location_info := LocationInfo file_1 1156 29 1156 64.
  Definition loc_323 : location_info := LocationInfo file_1 1156 30 1156 52.
  Definition loc_324 : location_info := LocationInfo file_1 1156 40 1156 51.
  Definition loc_325 : location_info := LocationInfo file_1 1156 40 1156 51.
  Definition loc_326 : location_info := LocationInfo file_1 1156 42 1156 43.
  Definition loc_327 : location_info := LocationInfo file_1 1156 42 1156 43.
  Definition loc_328 : location_info := LocationInfo file_1 1156 54 1156 62.
  Definition loc_329 : location_info := LocationInfo file_1 1156 54 1156 58.
  Definition loc_330 : location_info := LocationInfo file_1 1156 54 1156 58.
  Definition loc_331 : location_info := LocationInfo file_1 1156 61 1156 62.
  Definition loc_332 : location_info := LocationInfo file_1 1156 66 1156 80.
  Definition loc_333 : location_info := LocationInfo file_1 1156 66 1156 80.
  Definition loc_334 : location_info := LocationInfo file_1 1156 66 1156 80.
  Definition loc_335 : location_info := LocationInfo file_1 1156 66 1156 73.
  Definition loc_336 : location_info := LocationInfo file_1 1156 66 1156 73.
  Definition loc_337 : location_info := LocationInfo file_1 1156 67 1156 68.
  Definition loc_338 : location_info := LocationInfo file_1 1156 67 1156 68.
  Definition loc_339 : location_info := LocationInfo file_1 1156 74 1156 79.
  Definition loc_340 : location_info := LocationInfo file_1 1156 74 1156 79.
  Definition loc_341 : location_info := LocationInfo file_1 1154 12 1154 103.
  Definition loc_342 : location_info := LocationInfo file_1 1154 40 1154 103.
  Definition loc_343 : location_info := LocationInfo file_1 1154 12 1154 103.
  Definition loc_344 : location_info := LocationInfo file_1 1154 35 1154 38.
  Definition loc_345 : location_info := LocationInfo file_1 1154 37 1154 38.
  Definition loc_346 : location_info := LocationInfo file_1 1154 35 1154 38.
  Definition loc_347 : location_info := LocationInfo file_1 1154 35 1154 38.
  Definition loc_348 : location_info := LocationInfo file_1 1154 37 1154 38.
  Definition loc_350 : location_info := LocationInfo file_1 1154 40 1154 55.
  Definition loc_351 : location_info := LocationInfo file_1 1154 40 1154 55.
  Definition loc_352 : location_info := LocationInfo file_1 1154 56 1154 89.
  Definition loc_353 : location_info := LocationInfo file_1 1154 57 1154 89.
  Definition loc_354 : location_info := LocationInfo file_1 1154 57 1154 89.
  Definition loc_355 : location_info := LocationInfo file_1 1154 58 1154 80.
  Definition loc_356 : location_info := LocationInfo file_1 1154 68 1154 79.
  Definition loc_357 : location_info := LocationInfo file_1 1154 68 1154 79.
  Definition loc_358 : location_info := LocationInfo file_1 1154 70 1154 71.
  Definition loc_359 : location_info := LocationInfo file_1 1154 70 1154 71.
  Definition loc_360 : location_info := LocationInfo file_1 1154 82 1154 87.
  Definition loc_361 : location_info := LocationInfo file_1 1154 82 1154 83.
  Definition loc_362 : location_info := LocationInfo file_1 1154 82 1154 83.
  Definition loc_363 : location_info := LocationInfo file_1 1154 86 1154 87.
  Definition loc_364 : location_info := LocationInfo file_1 1154 91 1154 101.
  Definition loc_365 : location_info := LocationInfo file_1 1154 91 1154 101.
  Definition loc_366 : location_info := LocationInfo file_1 1154 91 1154 101.
  Definition loc_367 : location_info := LocationInfo file_1 1154 91 1154 98.
  Definition loc_368 : location_info := LocationInfo file_1 1154 91 1154 98.
  Definition loc_369 : location_info := LocationInfo file_1 1154 92 1154 93.
  Definition loc_370 : location_info := LocationInfo file_1 1154 92 1154 93.
  Definition loc_371 : location_info := LocationInfo file_1 1154 99 1154 100.
  Definition loc_372 : location_info := LocationInfo file_1 1154 99 1154 100.
  Definition loc_373 : location_info := LocationInfo file_1 1154 24 1154 33.
  Definition loc_374 : location_info := LocationInfo file_1 1154 24 1154 25.
  Definition loc_375 : location_info := LocationInfo file_1 1154 24 1154 25.
  Definition loc_376 : location_info := LocationInfo file_1 1154 28 1154 33.
  Definition loc_377 : location_info := LocationInfo file_1 1154 28 1154 33.
  Definition loc_378 : location_info := LocationInfo file_1 1154 17 1154 18.
  Definition loc_379 : location_info := LocationInfo file_1 1154 21 1154 22.
  Definition loc_380 : location_info := LocationInfo file_1 1143 12 1143 21.
  Definition loc_381 : location_info := LocationInfo file_1 1143 13 1143 14.
  Definition loc_382 : location_info := LocationInfo file_1 1143 13 1143 14.
  Definition loc_383 : location_info := LocationInfo file_1 1143 24 1143 49.
  Definition loc_384 : location_info := LocationInfo file_1 1143 24 1143 38.
  Definition loc_385 : location_info := LocationInfo file_1 1143 24 1143 38.
  Definition loc_386 : location_info := LocationInfo file_1 1143 39 1143 43.
  Definition loc_387 : location_info := LocationInfo file_1 1143 39 1143 43.
  Definition loc_388 : location_info := LocationInfo file_1 1143 45 1143 48.
  Definition loc_391 : location_info := LocationInfo file_1 1173 10 1179 11.
  Definition loc_392 : location_info := LocationInfo file_1 1181 10 1181 69.
  Definition loc_393 : location_info := LocationInfo file_1 1182 10 1182 78.
  Definition loc_394 : location_info := LocationInfo file_1 1182 10 1182 38.
  Definition loc_395 : location_info := LocationInfo file_1 1182 10 1182 38.
  Definition loc_396 : location_info := LocationInfo file_1 1182 11 1182 33.
  Definition loc_397 : location_info := LocationInfo file_1 1182 21 1182 32.
  Definition loc_398 : location_info := LocationInfo file_1 1182 21 1182 32.
  Definition loc_399 : location_info := LocationInfo file_1 1182 23 1182 24.
  Definition loc_400 : location_info := LocationInfo file_1 1182 23 1182 24.
  Definition loc_401 : location_info := LocationInfo file_1 1182 35 1182 36.
  Definition loc_402 : location_info := LocationInfo file_1 1182 41 1182 77.
  Definition loc_403 : location_info := LocationInfo file_1 1182 42 1182 72.
  Definition loc_404 : location_info := LocationInfo file_1 1182 51 1182 72.
  Definition loc_405 : location_info := LocationInfo file_1 1182 53 1182 65.
  Definition loc_406 : location_info := LocationInfo file_1 1182 62 1182 65.
  Definition loc_407 : location_info := LocationInfo file_1 1182 69 1182 70.
  Definition loc_408 : location_info := LocationInfo file_1 1182 75 1182 76.
  Definition loc_409 : location_info := LocationInfo file_1 1181 10 1181 38.
  Definition loc_410 : location_info := LocationInfo file_1 1181 10 1181 38.
  Definition loc_411 : location_info := LocationInfo file_1 1181 11 1181 33.
  Definition loc_412 : location_info := LocationInfo file_1 1181 21 1181 32.
  Definition loc_413 : location_info := LocationInfo file_1 1181 21 1181 32.
  Definition loc_414 : location_info := LocationInfo file_1 1181 23 1181 24.
  Definition loc_415 : location_info := LocationInfo file_1 1181 23 1181 24.
  Definition loc_416 : location_info := LocationInfo file_1 1181 35 1181 36.
  Definition loc_417 : location_info := LocationInfo file_1 1181 41 1181 68.
  Definition loc_418 : location_info := LocationInfo file_1 1181 48 1181 68.
  Definition loc_419 : location_info := LocationInfo file_1 1181 49 1181 56.
  Definition loc_420 : location_info := LocationInfo file_1 1181 49 1181 56.
  Definition loc_421 : location_info := LocationInfo file_1 1181 50 1181 51.
  Definition loc_422 : location_info := LocationInfo file_1 1181 50 1181 51.
  Definition loc_423 : location_info := LocationInfo file_1 1181 57 1181 67.
  Definition loc_424 : location_info := LocationInfo file_1 1181 57 1181 67.
  Definition loc_425 : location_info := LocationInfo file_1 1181 57 1181 67.
  Definition loc_426 : location_info := LocationInfo file_1 1181 57 1181 64.
  Definition loc_427 : location_info := LocationInfo file_1 1181 57 1181 64.
  Definition loc_428 : location_info := LocationInfo file_1 1181 58 1181 59.
  Definition loc_429 : location_info := LocationInfo file_1 1181 58 1181 59.
  Definition loc_430 : location_info := LocationInfo file_1 1181 65 1181 66.
  Definition loc_431 : location_info := LocationInfo file_1 1181 65 1181 66.
  Definition loc_432 : location_info := LocationInfo file_1 1173 27 1176 11.
  Definition loc_433 : location_info := LocationInfo file_1 1175 12 1175 59.
  Definition loc_434 : location_info := LocationInfo file_1 1175 12 1175 35.
  Definition loc_435 : location_info := LocationInfo file_1 1175 12 1175 35.
  Definition loc_436 : location_info := LocationInfo file_1 1175 36 1175 37.
  Definition loc_437 : location_info := LocationInfo file_1 1175 36 1175 37.
  Definition loc_438 : location_info := LocationInfo file_1 1175 39 1175 44.
  Definition loc_439 : location_info := LocationInfo file_1 1175 39 1175 44.
  Definition loc_440 : location_info := LocationInfo file_1 1175 46 1175 51.
  Definition loc_441 : location_info := LocationInfo file_1 1175 46 1175 51.
  Definition loc_442 : location_info := LocationInfo file_1 1175 53 1175 57.
  Definition loc_443 : location_info := LocationInfo file_1 1175 53 1175 57.
  Definition loc_444 : location_info := LocationInfo file_1 1176 17 1179 11.
  Definition loc_445 : location_info := LocationInfo file_1 1178 12 1178 57.
  Definition loc_446 : location_info := LocationInfo file_1 1178 12 1178 33.
  Definition loc_447 : location_info := LocationInfo file_1 1178 12 1178 33.
  Definition loc_448 : location_info := LocationInfo file_1 1178 34 1178 35.
  Definition loc_449 : location_info := LocationInfo file_1 1178 34 1178 35.
  Definition loc_450 : location_info := LocationInfo file_1 1178 37 1178 42.
  Definition loc_451 : location_info := LocationInfo file_1 1178 37 1178 42.
  Definition loc_452 : location_info := LocationInfo file_1 1178 44 1178 49.
  Definition loc_453 : location_info := LocationInfo file_1 1178 44 1178 49.
  Definition loc_454 : location_info := LocationInfo file_1 1178 51 1178 55.
  Definition loc_455 : location_info := LocationInfo file_1 1178 51 1178 55.
  Definition loc_456 : location_info := LocationInfo file_1 1173 14 1173 25.
  Definition loc_457 : location_info := LocationInfo file_1 1173 14 1173 18.
  Definition loc_458 : location_info := LocationInfo file_1 1173 14 1173 18.
  Definition loc_459 : location_info := LocationInfo file_1 1173 22 1173 25.
  Definition loc_462 : location_info := LocationInfo file_1 1188 10 1188 22.
  Definition loc_463 : location_info := LocationInfo file_1 1190 10 1190 59.
  Definition loc_464 : location_info := LocationInfo file_1 1192 10 1192 44.
  Definition loc_465 : location_info := LocationInfo file_1 1193 10 1193 47.
  Definition loc_466 : location_info := LocationInfo file_1 1196 10 1196 61.
  Definition loc_467 : location_info := LocationInfo file_1 1196 10 1196 21.
  Definition loc_468 : location_info := LocationInfo file_1 1196 10 1196 21.
  Definition loc_469 : location_info := LocationInfo file_1 1196 22 1196 52.
  Definition loc_470 : location_info := LocationInfo file_1 1196 23 1196 52.
  Definition loc_471 : location_info := LocationInfo file_1 1196 23 1196 52.
  Definition loc_472 : location_info := LocationInfo file_1 1196 24 1196 47.
  Definition loc_473 : location_info := LocationInfo file_1 1196 34 1196 46.
  Definition loc_474 : location_info := LocationInfo file_1 1196 34 1196 46.
  Definition loc_475 : location_info := LocationInfo file_1 1196 34 1196 46.
  Definition loc_476 : location_info := LocationInfo file_1 1196 35 1196 42.
  Definition loc_477 : location_info := LocationInfo file_1 1196 35 1196 42.
  Definition loc_478 : location_info := LocationInfo file_1 1196 36 1196 37.
  Definition loc_479 : location_info := LocationInfo file_1 1196 36 1196 37.
  Definition loc_480 : location_info := LocationInfo file_1 1196 43 1196 44.
  Definition loc_481 : location_info := LocationInfo file_1 1196 43 1196 44.
  Definition loc_482 : location_info := LocationInfo file_1 1196 49 1196 50.
  Definition loc_483 : location_info := LocationInfo file_1 1196 54 1196 59.
  Definition loc_484 : location_info := LocationInfo file_1 1196 54 1196 59.
  Definition loc_485 : location_info := LocationInfo file_1 1193 10 1193 34.
  Definition loc_486 : location_info := LocationInfo file_1 1193 10 1193 34.
  Definition loc_487 : location_info := LocationInfo file_1 1193 11 1193 29.
  Definition loc_488 : location_info := LocationInfo file_1 1193 21 1193 28.
  Definition loc_489 : location_info := LocationInfo file_1 1193 21 1193 28.
  Definition loc_490 : location_info := LocationInfo file_1 1193 31 1193 32.
  Definition loc_491 : location_info := LocationInfo file_1 1193 37 1193 46.
  Definition loc_492 : location_info := LocationInfo file_1 1193 37 1193 46.
  Definition loc_493 : location_info := LocationInfo file_1 1193 38 1193 39.
  Definition loc_494 : location_info := LocationInfo file_1 1193 38 1193 39.
  Definition loc_495 : location_info := LocationInfo file_1 1192 10 1192 15.
  Definition loc_496 : location_info := LocationInfo file_1 1192 18 1192 43.
  Definition loc_497 : location_info := LocationInfo file_1 1192 18 1192 34.
  Definition loc_498 : location_info := LocationInfo file_1 1192 18 1192 34.
  Definition loc_499 : location_info := LocationInfo file_1 1192 35 1192 36.
  Definition loc_500 : location_info := LocationInfo file_1 1192 35 1192 36.
  Definition loc_501 : location_info := LocationInfo file_1 1192 38 1192 39.
  Definition loc_502 : location_info := LocationInfo file_1 1192 41 1192 42.
  Definition loc_503 : location_info := LocationInfo file_1 1190 10 1190 32.
  Definition loc_504 : location_info := LocationInfo file_1 1190 10 1190 32.
  Definition loc_505 : location_info := LocationInfo file_1 1190 33 1190 34.
  Definition loc_506 : location_info := LocationInfo file_1 1190 33 1190 34.
  Definition loc_507 : location_info := LocationInfo file_1 1190 36 1190 41.
  Definition loc_508 : location_info := LocationInfo file_1 1190 36 1190 41.
  Definition loc_509 : location_info := LocationInfo file_1 1190 43 1190 48.
  Definition loc_510 : location_info := LocationInfo file_1 1190 43 1190 48.
  Definition loc_511 : location_info := LocationInfo file_1 1190 50 1190 54.
  Definition loc_512 : location_info := LocationInfo file_1 1190 50 1190 54.
  Definition loc_513 : location_info := LocationInfo file_1 1190 56 1190 57.
  Definition loc_514 : location_info := LocationInfo file_1 1190 56 1190 57.
  Definition loc_517 : location_info := LocationInfo file_1 1202 8 1202 14.
  Definition loc_518 : location_info := LocationInfo file_1 1213 8 1215 9.
  Definition loc_519 : location_info := LocationInfo file_1 1213 13 1213 16.
  Definition loc_520 : location_info := LocationInfo file_1 1213 8 1215 9.
  Definition loc_521 : location_info := LocationInfo file_1 1213 34 1215 9.
  Definition loc_522 : location_info := LocationInfo file_1 1214 10 1214 58.
  Definition loc_523 : location_info := LocationInfo file_1 1213 8 1215 9.
  Definition loc_524 : location_info := LocationInfo file_1 1213 29 1213 32.
  Definition loc_525 : location_info := LocationInfo file_1 1213 29 1213 30.
  Definition loc_526 : location_info := LocationInfo file_1 1214 10 1214 31.
  Definition loc_527 : location_info := LocationInfo file_1 1214 10 1214 31.
  Definition loc_528 : location_info := LocationInfo file_1 1214 32 1214 33.
  Definition loc_529 : location_info := LocationInfo file_1 1214 32 1214 33.
  Definition loc_530 : location_info := LocationInfo file_1 1214 35 1214 40.
  Definition loc_531 : location_info := LocationInfo file_1 1214 35 1214 40.
  Definition loc_532 : location_info := LocationInfo file_1 1214 42 1214 47.
  Definition loc_533 : location_info := LocationInfo file_1 1214 42 1214 47.
  Definition loc_534 : location_info := LocationInfo file_1 1214 49 1214 53.
  Definition loc_535 : location_info := LocationInfo file_1 1214 49 1214 53.
  Definition loc_536 : location_info := LocationInfo file_1 1214 55 1214 56.
  Definition loc_537 : location_info := LocationInfo file_1 1214 55 1214 56.
  Definition loc_538 : location_info := LocationInfo file_1 1213 18 1213 27.
  Definition loc_539 : location_info := LocationInfo file_1 1213 18 1213 19.
  Definition loc_540 : location_info := LocationInfo file_1 1213 18 1213 19.
  Definition loc_541 : location_info := LocationInfo file_1 1213 22 1213 27.
  Definition loc_542 : location_info := LocationInfo file_1 1213 22 1213 27.
  Definition loc_543 : location_info := LocationInfo file_1 1213 13 1213 14.
  Definition loc_544 : location_info := LocationInfo file_1 1213 15 1213 16.
  Definition loc_547 : location_info := LocationInfo file_1 1221 8 1221 17.
  Definition loc_548 : location_info := LocationInfo file_1 1222 8 1222 18.
  Definition loc_549 : location_info := LocationInfo file_1 1225 8 1225 40.
  Definition loc_550 : location_info := LocationInfo file_1 1226 8 1226 25.
  Definition loc_551 : location_info := LocationInfo file_1 1228 8 1228 30.
  Definition loc_552 : location_info := LocationInfo file_1 1229 8 1229 29.
  Definition loc_553 : location_info := LocationInfo file_1 1233 8 1233 42.
  Definition loc_554 : location_info := LocationInfo file_1 1237 8 1237 33.
  Definition loc_555 : location_info := LocationInfo file_1 1239 8 1239 54.
  Definition loc_556 : location_info := LocationInfo file_1 1240 8 1240 25.
  Definition loc_557 : location_info := LocationInfo file_1 1242 8 1242 35.
  Definition loc_558 : location_info := LocationInfo file_1 1244 8 1244 46.
  Definition loc_559 : location_info := LocationInfo file_1 1244 8 1244 15.
  Definition loc_560 : location_info := LocationInfo file_1 1244 9 1244 10.
  Definition loc_561 : location_info := LocationInfo file_1 1244 9 1244 10.
  Definition loc_562 : location_info := LocationInfo file_1 1244 18 1244 45.
  Definition loc_563 : location_info := LocationInfo file_1 1244 18 1244 37.
  Definition loc_564 : location_info := LocationInfo file_1 1244 18 1244 33.
  Definition loc_565 : location_info := LocationInfo file_1 1244 18 1244 25.
  Definition loc_566 : location_info := LocationInfo file_1 1244 18 1244 25.
  Definition loc_567 : location_info := LocationInfo file_1 1244 19 1244 20.
  Definition loc_568 : location_info := LocationInfo file_1 1244 19 1244 20.
  Definition loc_569 : location_info := LocationInfo file_1 1244 28 1244 33.
  Definition loc_570 : location_info := LocationInfo file_1 1244 28 1244 33.
  Definition loc_571 : location_info := LocationInfo file_1 1244 36 1244 37.
  Definition loc_572 : location_info := LocationInfo file_1 1244 40 1244 45.
  Definition loc_573 : location_info := LocationInfo file_1 1244 40 1244 45.
  Definition loc_574 : location_info := LocationInfo file_1 1242 8 1242 17.
  Definition loc_575 : location_info := LocationInfo file_1 1242 9 1242 10.
  Definition loc_576 : location_info := LocationInfo file_1 1242 9 1242 10.
  Definition loc_577 : location_info := LocationInfo file_1 1242 20 1242 34.
  Definition loc_578 : location_info := LocationInfo file_1 1242 20 1242 34.
  Definition loc_579 : location_info := LocationInfo file_1 1242 20 1242 34.
  Definition loc_580 : location_info := LocationInfo file_1 1242 20 1242 27.
  Definition loc_581 : location_info := LocationInfo file_1 1242 20 1242 27.
  Definition loc_582 : location_info := LocationInfo file_1 1242 21 1242 22.
  Definition loc_583 : location_info := LocationInfo file_1 1242 21 1242 22.
  Definition loc_584 : location_info := LocationInfo file_1 1242 28 1242 33.
  Definition loc_585 : location_info := LocationInfo file_1 1242 28 1242 33.
  Definition loc_586 : location_info := LocationInfo file_1 1240 8 1240 15.
  Definition loc_587 : location_info := LocationInfo file_1 1240 9 1240 10.
  Definition loc_588 : location_info := LocationInfo file_1 1240 9 1240 10.
  Definition loc_589 : location_info := LocationInfo file_1 1240 8 1240 25.
  Definition loc_590 : location_info := LocationInfo file_1 1240 8 1240 25.
  Definition loc_591 : location_info := LocationInfo file_1 1240 8 1240 15.
  Definition loc_592 : location_info := LocationInfo file_1 1240 9 1240 10.
  Definition loc_593 : location_info := LocationInfo file_1 1240 9 1240 10.
  Definition loc_594 : location_info := LocationInfo file_1 1240 19 1240 24.
  Definition loc_595 : location_info := LocationInfo file_1 1240 19 1240 24.
  Definition loc_596 : location_info := LocationInfo file_1 1239 8 1239 30.
  Definition loc_597 : location_info := LocationInfo file_1 1239 8 1239 30.
  Definition loc_598 : location_info := LocationInfo file_1 1239 31 1239 32.
  Definition loc_599 : location_info := LocationInfo file_1 1239 31 1239 32.
  Definition loc_600 : location_info := LocationInfo file_1 1239 34 1239 39.
  Definition loc_601 : location_info := LocationInfo file_1 1239 34 1239 39.
  Definition loc_602 : location_info := LocationInfo file_1 1239 41 1239 46.
  Definition loc_603 : location_info := LocationInfo file_1 1239 41 1239 46.
  Definition loc_604 : location_info := LocationInfo file_1 1239 48 1239 52.
  Definition loc_605 : location_info := LocationInfo file_1 1239 48 1239 52.
  Definition loc_606 : location_info := LocationInfo file_1 1237 8 1237 12.
  Definition loc_607 : location_info := LocationInfo file_1 1237 15 1237 32.
  Definition loc_608 : location_info := LocationInfo file_1 1237 15 1237 28.
  Definition loc_609 : location_info := LocationInfo file_1 1237 15 1237 20.
  Definition loc_610 : location_info := LocationInfo file_1 1237 15 1237 20.
  Definition loc_611 : location_info := LocationInfo file_1 1237 23 1237 28.
  Definition loc_612 : location_info := LocationInfo file_1 1237 23 1237 28.
  Definition loc_613 : location_info := LocationInfo file_1 1237 31 1237 32.
  Definition loc_614 : location_info := LocationInfo file_1 1233 8 1233 31.
  Definition loc_615 : location_info := LocationInfo file_1 1233 8 1233 31.
  Definition loc_616 : location_info := LocationInfo file_1 1233 32 1233 33.
  Definition loc_617 : location_info := LocationInfo file_1 1233 32 1233 33.
  Definition loc_618 : location_info := LocationInfo file_1 1233 35 1233 40.
  Definition loc_619 : location_info := LocationInfo file_1 1233 35 1233 40.
  Definition loc_620 : location_info := LocationInfo file_1 1229 8 1229 16.
  Definition loc_621 : location_info := LocationInfo file_1 1229 9 1229 16.
  Definition loc_622 : location_info := LocationInfo file_1 1229 9 1229 16.
  Definition loc_623 : location_info := LocationInfo file_1 1229 10 1229 11.
  Definition loc_624 : location_info := LocationInfo file_1 1229 10 1229 11.
  Definition loc_625 : location_info := LocationInfo file_1 1229 19 1229 28.
  Definition loc_626 : location_info := LocationInfo file_1 1229 19 1229 28.
  Definition loc_627 : location_info := LocationInfo file_1 1229 20 1229 21.
  Definition loc_628 : location_info := LocationInfo file_1 1229 20 1229 21.
  Definition loc_629 : location_info := LocationInfo file_1 1228 8 1228 15.
  Definition loc_630 : location_info := LocationInfo file_1 1228 9 1228 10.
  Definition loc_631 : location_info := LocationInfo file_1 1228 9 1228 10.
  Definition loc_632 : location_info := LocationInfo file_1 1228 18 1228 29.
  Definition loc_633 : location_info := LocationInfo file_1 1228 18 1228 25.
  Definition loc_634 : location_info := LocationInfo file_1 1228 18 1228 25.
  Definition loc_635 : location_info := LocationInfo file_1 1228 19 1228 20.
  Definition loc_636 : location_info := LocationInfo file_1 1228 19 1228 20.
  Definition loc_637 : location_info := LocationInfo file_1 1228 28 1228 29.
  Definition loc_638 : location_info := LocationInfo file_1 1226 8 1226 15.
  Definition loc_639 : location_info := LocationInfo file_1 1226 9 1226 10.
  Definition loc_640 : location_info := LocationInfo file_1 1226 9 1226 10.
  Definition loc_641 : location_info := LocationInfo file_1 1226 8 1226 25.
  Definition loc_642 : location_info := LocationInfo file_1 1226 8 1226 25.
  Definition loc_643 : location_info := LocationInfo file_1 1226 8 1226 15.
  Definition loc_644 : location_info := LocationInfo file_1 1226 9 1226 10.
  Definition loc_645 : location_info := LocationInfo file_1 1226 9 1226 10.
  Definition loc_646 : location_info := LocationInfo file_1 1226 19 1226 24.
  Definition loc_647 : location_info := LocationInfo file_1 1226 19 1226 24.
  Definition loc_648 : location_info := LocationInfo file_1 1225 8 1225 29.
  Definition loc_649 : location_info := LocationInfo file_1 1225 8 1225 29.
  Definition loc_650 : location_info := LocationInfo file_1 1225 30 1225 31.
  Definition loc_651 : location_info := LocationInfo file_1 1225 30 1225 31.
  Definition loc_652 : location_info := LocationInfo file_1 1225 33 1225 38.
  Definition loc_653 : location_info := LocationInfo file_1 1225 33 1225 38.
  Definition loc_656 : location_info := LocationInfo file_1 1249 8 1249 29.
  Definition loc_657 : location_info := LocationInfo file_1 1250 8 1250 18.
  Definition loc_658 : location_info := LocationInfo file_1 1252 8 1252 29.
  Definition loc_659 : location_info := LocationInfo file_1 1253 8 1253 18.
  Definition loc_660 : location_info := LocationInfo file_1 1255 8 1255 29.
  Definition loc_661 : location_info := LocationInfo file_1 1256 8 1256 18.
  Definition loc_662 : location_info := LocationInfo file_1 1257 8 1257 24.
  Definition loc_663 : location_info := LocationInfo file_1 1258 8 1258 18.
  Definition loc_664 : location_info := LocationInfo file_1 1258 18 1259 36.
  Definition loc_665 : location_info := LocationInfo file_1 1261 8 1261 71.
  Definition loc_666 : location_info := LocationInfo file_1 1263 8 1263 55.
  Definition loc_667 : location_info := LocationInfo file_1 1263 55 1264 28.
  Definition loc_668 : location_info := LocationInfo file_1 1263 8 1263 30.
  Definition loc_669 : location_info := LocationInfo file_1 1263 8 1263 30.
  Definition loc_670 : location_info := LocationInfo file_1 1263 31 1263 32.
  Definition loc_671 : location_info := LocationInfo file_1 1263 31 1263 32.
  Definition loc_672 : location_info := LocationInfo file_1 1263 34 1263 39.
  Definition loc_673 : location_info := LocationInfo file_1 1263 34 1263 39.
  Definition loc_674 : location_info := LocationInfo file_1 1263 41 1263 46.
  Definition loc_675 : location_info := LocationInfo file_1 1263 41 1263 46.
  Definition loc_676 : location_info := LocationInfo file_1 1263 48 1263 53.
  Definition loc_677 : location_info := LocationInfo file_1 1263 48 1263 53.
  Definition loc_678 : location_info := LocationInfo file_1 1261 23 1261 71.
  Definition loc_679 : location_info := LocationInfo file_1 1261 25 1261 47.
  Definition loc_680 : location_info := LocationInfo file_1 1261 48 1261 69.
  Definition loc_681 : location_info := LocationInfo file_1 1261 48 1261 56.
  Definition loc_682 : location_info := LocationInfo file_1 1261 49 1261 56.
  Definition loc_683 : location_info := LocationInfo file_1 1261 49 1261 56.
  Definition loc_684 : location_info := LocationInfo file_1 1261 50 1261 51.
  Definition loc_685 : location_info := LocationInfo file_1 1261 50 1261 51.
  Definition loc_686 : location_info := LocationInfo file_1 1261 59 1261 68.
  Definition loc_687 : location_info := LocationInfo file_1 1261 59 1261 68.
  Definition loc_688 : location_info := LocationInfo file_1 1261 60 1261 61.
  Definition loc_689 : location_info := LocationInfo file_1 1261 60 1261 61.
  Definition loc_690 : location_info := LocationInfo file_1 1261 25 1261 32.
  Definition loc_691 : location_info := LocationInfo file_1 1261 26 1261 27.
  Definition loc_692 : location_info := LocationInfo file_1 1261 26 1261 27.
  Definition loc_693 : location_info := LocationInfo file_1 1261 35 1261 46.
  Definition loc_694 : location_info := LocationInfo file_1 1261 35 1261 42.
  Definition loc_695 : location_info := LocationInfo file_1 1261 35 1261 42.
  Definition loc_696 : location_info := LocationInfo file_1 1261 36 1261 37.
  Definition loc_697 : location_info := LocationInfo file_1 1261 36 1261 37.
  Definition loc_698 : location_info := LocationInfo file_1 1261 45 1261 46.
  Definition loc_699 : location_info := LocationInfo file_1 1261 8 1261 71.
  Definition loc_700 : location_info := LocationInfo file_1 1261 12 1261 21.
  Definition loc_701 : location_info := LocationInfo file_1 1261 12 1261 17.
  Definition loc_702 : location_info := LocationInfo file_1 1261 12 1261 17.
  Definition loc_703 : location_info := LocationInfo file_1 1261 20 1261 21.
  Definition loc_704 : location_info := LocationInfo file_1 1256 8 1256 15.
  Definition loc_705 : location_info := LocationInfo file_1 1256 9 1256 10.
  Definition loc_706 : location_info := LocationInfo file_1 1256 9 1256 10.
  Definition loc_707 : location_info := LocationInfo file_1 1255 20 1255 28.
  Definition loc_708 : location_info := LocationInfo file_1 1255 20 1255 28.
  Definition loc_709 : location_info := LocationInfo file_1 1255 21 1255 28.
  Definition loc_710 : location_info := LocationInfo file_1 1255 21 1255 28.
  Definition loc_711 : location_info := LocationInfo file_1 1255 22 1255 23.
  Definition loc_712 : location_info := LocationInfo file_1 1255 22 1255 23.
  Definition loc_715 : location_info := LocationInfo file_1 1253 8 1253 15.
  Definition loc_716 : location_info := LocationInfo file_1 1253 9 1253 10.
  Definition loc_717 : location_info := LocationInfo file_1 1253 9 1253 10.
  Definition loc_718 : location_info := LocationInfo file_1 1252 20 1252 28.
  Definition loc_719 : location_info := LocationInfo file_1 1252 20 1252 28.
  Definition loc_720 : location_info := LocationInfo file_1 1252 21 1252 28.
  Definition loc_721 : location_info := LocationInfo file_1 1252 21 1252 28.
  Definition loc_722 : location_info := LocationInfo file_1 1252 22 1252 23.
  Definition loc_723 : location_info := LocationInfo file_1 1252 22 1252 23.
  Definition loc_726 : location_info := LocationInfo file_1 1250 8 1250 15.
  Definition loc_727 : location_info := LocationInfo file_1 1250 9 1250 10.
  Definition loc_728 : location_info := LocationInfo file_1 1250 9 1250 10.
  Definition loc_729 : location_info := LocationInfo file_1 1249 20 1249 28.
  Definition loc_730 : location_info := LocationInfo file_1 1249 20 1249 28.
  Definition loc_731 : location_info := LocationInfo file_1 1249 21 1249 28.
  Definition loc_732 : location_info := LocationInfo file_1 1249 21 1249 28.
  Definition loc_733 : location_info := LocationInfo file_1 1249 22 1249 23.
  Definition loc_734 : location_info := LocationInfo file_1 1249 22 1249 23.

  (* Definition of struct [__cerbty_unnamed_tag_486]. *)
  Program Definition struct___cerbty_unnamed_tag_486 := {|
    sl_members := [
      (Some "__dummy_max_align_t", void*)
    ];
  |}.
  Solve Obligations with solve_struct_obligations.

  (* Definition of struct [vm_state]. *)
  Program Definition struct_vm_state := {|
    sl_members := [
      (Some "accu", it_layout i64);
      (Some "env", it_layout i64);
      (Some "global_data", it_layout i64);
      (Some "atom_tbl", it_layout i64);
      (Some "extra_args", it_layout i64);
      (Some "pc", void*);
      (Some "sp", void*)
    ];
  |}.
  Solve Obligations with solve_struct_obligations.

  (* Definition of function [copy_alloc_id]. *)
  Definition impl_copy_alloc_id : function := {|
    f_args := [
      ("to", it_layout uintptr_t);
      ("from", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_2 ;
        Return (LocInfoE loc_3 (CopyAllocId (IntOp uintptr_t) (LocInfoE loc_5 (use{IntOp uintptr_t} (LocInfoE loc_6 ("to")))) (LocInfoE loc_7 (use{PtrOp} (LocInfoE loc_8 ("from"))))))
      ]> $∅
    )%E
  |}.

  (* Definition of function [step_SETFIELD]. *)
  Definition impl_step_SETFIELD (global_caml_modify : loc): function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_12 ;
        expr: (LocInfoE loc_12 (Call (LocInfoE loc_22 (global_caml_modify)) [@{expr} LocInfoE loc_23 (&(LocInfoE loc_25 ((LocInfoE loc_26 (UnOp (CastOp $ PtrOp) (IntOp i64) (LocInfoE loc_27 (use{IntOp i64} (LocInfoE loc_28 ((LocInfoE loc_29 (!{PtrOp} (LocInfoE loc_30 ("s")))) at{struct_vm_state} "accu")))))) at_offset{it_layout i64, PtrOp, IntOp i32} (LocInfoE loc_31 (use{IntOp i32} (LocInfoE loc_33 (!{PtrOp} (LocInfoE loc_34 ((LocInfoE loc_35 (!{PtrOp} (LocInfoE loc_36 ("s")))) at{struct_vm_state} "pc"))))))))) ;
        LocInfoE loc_37 (use{IntOp i64} (LocInfoE loc_39 (!{PtrOp} (LocInfoE loc_40 ((LocInfoE loc_41 (!{PtrOp} (LocInfoE loc_42 ("s")))) at{struct_vm_state} "sp"))))) ])) ;
        locinfo: loc_13 ;
        LocInfoE loc_18 ((LocInfoE loc_19 (!{PtrOp} (LocInfoE loc_20 ("s")))) at{struct_vm_state} "sp") <-{ PtrOp }
          LocInfoE loc_13 ((LocInfoE loc_13 (use{PtrOp} (LocInfoE loc_18 ((LocInfoE loc_19 (!{PtrOp} (LocInfoE loc_20 ("s")))) at{struct_vm_state} "sp")))) at_offset{it_layout i64, PtrOp, IntOp i32} (LocInfoE loc_13 (i2v 1 i32))) ;
        locinfo: loc_14 ;
        LocInfoE loc_15 ((LocInfoE loc_16 (!{PtrOp} (LocInfoE loc_17 ("s")))) at{struct_vm_state} "pc") <-{ PtrOp }
          LocInfoE loc_14 ((LocInfoE loc_14 (use{PtrOp} (LocInfoE loc_15 ((LocInfoE loc_16 (!{PtrOp} (LocInfoE loc_17 ("s")))) at{struct_vm_state} "pc")))) at_offset{it_layout i32, PtrOp, IntOp i32} (LocInfoE loc_14 (i2v 1 i32))) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_closurecofix_accu]. *)
  Definition impl_rocq_closurecofix_accu (global_accumulate global_rocq_alloc_small : loc): function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_45 ;
        LocInfoE loc_110 ((LocInfoE loc_111 (!{PtrOp} (LocInfoE loc_112 ("s")))) at{struct_vm_state} "accu") <-{ IntOp i64 }
          LocInfoE loc_113 (Call (LocInfoE loc_115 (global_rocq_alloc_small)) [@{expr} LocInfoE loc_116 (use{PtrOp} (LocInfoE loc_117 ("s"))) ;
          LocInfoE loc_118 (UnOp (CastOp $ IntOp u64) (IntOp i32) (LocInfoE loc_118 (i2v 3 i32))) ;
          LocInfoE loc_119 (UnOp (CastOp $ IntOp u32) (IntOp i32) (LocInfoE loc_119 (i2v 247 i32))) ]) ;
        locinfo: loc_46 ;
        LocInfoE loc_100 ((LocInfoE loc_101 (UnOp (CastOp $ PtrOp) (IntOp i64) (LocInfoE loc_102 (use{IntOp i64} (LocInfoE loc_103 ((LocInfoE loc_104 (!{PtrOp} (LocInfoE loc_105 ("s")))) at{struct_vm_state} "accu")))))) at_offset{it_layout i64, PtrOp, IntOp i32} (LocInfoE loc_106 (i2v 0 i32))) <-{ IntOp i64 }
          LocInfoE loc_107 (UnOp (CastOp $ IntOp i64) (PtrOp) (LocInfoE loc_108 (use{PtrOp} (LocInfoE loc_109 (global_accumulate))))) ;
        locinfo: loc_47 ;
        LocInfoE loc_85 ((LocInfoE loc_86 (UnOp (CastOp $ PtrOp) (IntOp i64) (LocInfoE loc_87 (use{IntOp i64} (LocInfoE loc_88 ((LocInfoE loc_89 (!{PtrOp} (LocInfoE loc_90 ("s")))) at{struct_vm_state} "accu")))))) at_offset{it_layout i64, PtrOp, IntOp i32} (LocInfoE loc_91 (i2v 1 i32))) <-{ IntOp i64 }
          LocInfoE loc_92 ((LocInfoE loc_93 (UnOp (CastOp $ IntOp i64) (IntOp u64) (LocInfoE loc_94 ((LocInfoE loc_95 (UnOp (CastOp $ IntOp u64) (IntOp i32) (LocInfoE loc_96 (i2v 2 i32)))) <<{IntOp u64, IntOp u64} (LocInfoE loc_97 (UnOp (CastOp $ IntOp u64) (IntOp i32) (LocInfoE loc_97 (i2v 1 i32)))))))) +{IntOp i64, IntOp i64} (LocInfoE loc_98 (UnOp (CastOp $ IntOp i64) (IntOp i32) (LocInfoE loc_98 (i2v 1 i32))))) ;
        locinfo: loc_48 ;
        LocInfoE loc_70 ((LocInfoE loc_71 (UnOp (CastOp $ PtrOp) (IntOp i64) (LocInfoE loc_72 (use{IntOp i64} (LocInfoE loc_73 ((LocInfoE loc_74 (!{PtrOp} (LocInfoE loc_75 ("s")))) at{struct_vm_state} "accu")))))) at_offset{it_layout i64, PtrOp, IntOp i32} (LocInfoE loc_76 (i2v 2 i32))) <-{ IntOp i64 }
          LocInfoE loc_77 ((LocInfoE loc_78 (UnOp (CastOp $ IntOp i64) (IntOp u64) (LocInfoE loc_79 ((LocInfoE loc_80 (UnOp (CastOp $ IntOp u64) (IntOp i32) (LocInfoE loc_81 (i2v 1 i32)))) <<{IntOp u64, IntOp u64} (LocInfoE loc_82 (UnOp (CastOp $ IntOp u64) (IntOp i32) (LocInfoE loc_82 (i2v 1 i32)))))))) +{IntOp i64, IntOp i64} (LocInfoE loc_83 (UnOp (CastOp $ IntOp i64) (IntOp i32) (LocInfoE loc_83 (i2v 1 i32))))) ;
        locinfo: loc_49 ;
        LocInfoE loc_60 ((LocInfoE loc_61 (!{PtrOp} (LocInfoE loc_62 ("s")))) at{struct_vm_state} "sp") <-{ PtrOp }
          LocInfoE loc_63 ((LocInfoE loc_64 (use{PtrOp} (LocInfoE loc_65 ((LocInfoE loc_66 (!{PtrOp} (LocInfoE loc_67 ("s")))) at{struct_vm_state} "sp")))) at_neg_offset{it_layout i64, PtrOp, IntOp i32} (LocInfoE loc_68 (i2v 1 i32))) ;
        locinfo: loc_50 ;
        LocInfoE loc_52 (!{PtrOp} (LocInfoE loc_53 ((LocInfoE loc_54 (!{PtrOp} (LocInfoE loc_55 ("s")))) at{struct_vm_state} "sp"))) <-{ IntOp i64 }
          LocInfoE loc_56 (use{IntOp i64} (LocInfoE loc_57 ((LocInfoE loc_58 (!{PtrOp} (LocInfoE loc_59 ("s")))) at{struct_vm_state} "accu"))) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_closurecofix_accus]. *)
  Definition impl_rocq_closurecofix_accus (global_rocq_closurecofix_accu : loc): function := {|
    f_args := [
      ("s", void*);
      ("nfunc", it_layout i32)
    ];
    f_local_vars := [
      ("i", it_layout i32)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_124 ;
        LocInfoE loc_140 ("i") <-{ IntOp i32 } LocInfoE loc_141 (i2v 0 i32) ;
        locinfo: loc_125 ;
        Goto "#1"
      ]> $
      <[ "#1" :=
        locinfo: loc_135 ;
        if{IntOp i32, None}: LocInfoE loc_135 ((LocInfoE loc_136 (use{IntOp i32} (LocInfoE loc_137 ("i")))) <{IntOp i32, IntOp i32, i32} (LocInfoE loc_138 (use{IntOp i32} (LocInfoE loc_139 ("nfunc")))))
        then
        locinfo: loc_127 ;
          Goto "#2"
        else
        Goto "#3"
      ]> $
      <[ "#2" :=
        locinfo: loc_127 ;
        expr: (LocInfoE loc_127 (Call (LocInfoE loc_132 (global_rocq_closurecofix_accu)) [@{expr} LocInfoE loc_133 (use{PtrOp} (LocInfoE loc_134 ("s"))) ])) ;
        locinfo: loc_128 ;
        Goto "__cerb_continue0"
      ]> $
      <[ "#3" :=
        Return (VOID)
      ]> $
      <[ "__cerb_continue0" :=
        locinfo: loc_129 ;
        LocInfoE loc_130 ("i") <-{ IntOp i32 }
          LocInfoE loc_129 ((LocInfoE loc_129 (use{IntOp i32} (LocInfoE loc_130 ("i")))) +{IntOp i32, IntOp i32} (LocInfoE loc_129 (i2v 1 i32))) ;
        locinfo: loc_125 ;
        Goto "#1"
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_closurecofix_small]. *)
  Definition impl_rocq_closurecofix_small (global_rocq_alloc_small : loc): function := {|
    f_args := [
      ("s", void*);
      ("nfunc", it_layout i32);
      ("nvars", it_layout i32);
      ("size", it_layout i32)
    ];
    f_local_vars := [
      ("j", it_layout i32)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_145 ;
        LocInfoE loc_251 ((LocInfoE loc_252 (!{PtrOp} (LocInfoE loc_253 ("s")))) at{struct_vm_state} "accu") <-{ IntOp i64 }
          LocInfoE loc_254 (Call (LocInfoE loc_256 (global_rocq_alloc_small)) [@{expr} LocInfoE loc_257 (use{PtrOp} (LocInfoE loc_258 ("s"))) ;
          LocInfoE loc_259 (UnOp (CastOp $ IntOp u64) (IntOp i32) (LocInfoE loc_259 (use{IntOp i32} (LocInfoE loc_260 ("size"))))) ;
          LocInfoE loc_261 (UnOp (CastOp $ IntOp u32) (IntOp i32) (LocInfoE loc_261 (i2v 247 i32))) ]) ;
        locinfo: loc_147 ;
        LocInfoE loc_249 ("j") <-{ IntOp i32 } LocInfoE loc_250 (i2v 0 i32) ;
        locinfo: loc_148 ;
        Goto "#1"
      ]> $
      <[ "#1" :=
        locinfo: loc_244 ;
        if{IntOp i32, None}: LocInfoE loc_244 ((LocInfoE loc_245 (use{IntOp i32} (LocInfoE loc_246 ("j")))) <{IntOp i32, IntOp i32, i32} (LocInfoE loc_247 (use{IntOp i32} (LocInfoE loc_248 ("nfunc")))))
        then
        locinfo: loc_216 ;
          Goto "#2"
        else
        locinfo: loc_149 ;
          Goto "#3"
      ]> $
      <[ "#2" :=
        locinfo: loc_216 ;
        LocInfoE loc_225 ((LocInfoE loc_226 (UnOp (CastOp $ PtrOp) (IntOp i64) (LocInfoE loc_227 (use{IntOp i64} (LocInfoE loc_228 ((LocInfoE loc_229 (!{PtrOp} (LocInfoE loc_230 ("s")))) at{struct_vm_state} "accu")))))) at_offset{it_layout i64, PtrOp, IntOp i32} (LocInfoE loc_231 ((LocInfoE loc_232 (use{IntOp i32} (LocInfoE loc_233 ("j")))) +{IntOp i32, IntOp i32} (LocInfoE loc_234 (i2v 2 i32))))) <-{ IntOp i64 }
          LocInfoE loc_235 (use{IntOp i64} (LocInfoE loc_237 ((LocInfoE loc_238 (!{PtrOp} (LocInfoE loc_239 ((LocInfoE loc_240 (!{PtrOp} (LocInfoE loc_241 ("s")))) at{struct_vm_state} "sp")))) at_offset{it_layout i64, PtrOp, IntOp i32} (LocInfoE loc_242 (use{IntOp i32} (LocInfoE loc_243 ("j"))))))) ;
        locinfo: loc_217 ;
        Goto "__cerb_continue1"
      ]> $
      <[ "#3" :=
        locinfo: loc_149 ;
        LocInfoE loc_196 ((LocInfoE loc_197 (UnOp (CastOp $ PtrOp) (IntOp i64) (LocInfoE loc_198 (use{IntOp i64} (LocInfoE loc_199 ((LocInfoE loc_200 (!{PtrOp} (LocInfoE loc_201 ("s")))) at{struct_vm_state} "accu")))))) at_offset{it_layout i64, PtrOp, IntOp i32} (LocInfoE loc_202 ((LocInfoE loc_203 (use{IntOp i32} (LocInfoE loc_204 ("size")))) -{IntOp i32, IntOp i32} (LocInfoE loc_205 (i2v 1 i32))))) <-{ IntOp i64 }
          LocInfoE loc_206 (use{IntOp i64} (LocInfoE loc_208 ((LocInfoE loc_209 (!{PtrOp} (LocInfoE loc_210 ((LocInfoE loc_211 (!{PtrOp} (LocInfoE loc_212 ("s")))) at{struct_vm_state} "sp")))) at_offset{it_layout i64, PtrOp, IntOp i32} (LocInfoE loc_213 (use{IntOp i32} (LocInfoE loc_214 ("nfunc"))))))) ;
        locinfo: loc_151 ;
        LocInfoE loc_190 ("j") <-{ IntOp i32 }
          LocInfoE loc_191 ((LocInfoE loc_192 (use{IntOp i32} (LocInfoE loc_193 ("nfunc")))) +{IntOp i32, IntOp i32} (LocInfoE loc_194 (i2v 1 i32))) ;
        locinfo: loc_152 ;
        Goto "#4"
      ]> $
      <[ "#4" :=
        locinfo: loc_182 ;
        if{IntOp i32, None}: LocInfoE loc_182 ((LocInfoE loc_183 (use{IntOp i32} (LocInfoE loc_184 ("j")))) ≤{IntOp i32, IntOp i32, i32} (LocInfoE loc_185 ((LocInfoE loc_186 (use{IntOp i32} (LocInfoE loc_187 ("nfunc")))) +{IntOp i32, IntOp i32} (LocInfoE loc_188 (use{IntOp i32} (LocInfoE loc_189 ("nvars")))))))
        then
        locinfo: loc_154 ;
          Goto "#5"
        else
        Goto "#6"
      ]> $
      <[ "#5" :=
        locinfo: loc_154 ;
        LocInfoE loc_163 ((LocInfoE loc_164 (UnOp (CastOp $ PtrOp) (IntOp i64) (LocInfoE loc_165 (use{IntOp i64} (LocInfoE loc_166 ((LocInfoE loc_167 (!{PtrOp} (LocInfoE loc_168 ("s")))) at{struct_vm_state} "accu")))))) at_offset{it_layout i64, PtrOp, IntOp i32} (LocInfoE loc_169 ((LocInfoE loc_170 (use{IntOp i32} (LocInfoE loc_171 ("j")))) +{IntOp i32, IntOp i32} (LocInfoE loc_172 (i2v 1 i32))))) <-{ IntOp i64 }
          LocInfoE loc_173 (use{IntOp i64} (LocInfoE loc_175 ((LocInfoE loc_176 (!{PtrOp} (LocInfoE loc_177 ((LocInfoE loc_178 (!{PtrOp} (LocInfoE loc_179 ("s")))) at{struct_vm_state} "sp")))) at_offset{it_layout i64, PtrOp, IntOp i32} (LocInfoE loc_180 (use{IntOp i32} (LocInfoE loc_181 ("j"))))))) ;
        locinfo: loc_155 ;
        Goto "__cerb_continue2"
      ]> $
      <[ "#6" :=
        Return (VOID)
      ]> $
      <[ "__cerb_continue1" :=
        locinfo: loc_218 ;
        LocInfoE loc_219 ("j") <-{ IntOp i32 }
          LocInfoE loc_220 ((LocInfoE loc_221 (use{IntOp i32} (LocInfoE loc_222 ("j")))) +{IntOp i32, IntOp i32} (i2v 1 i32)) ;
        locinfo: loc_148 ;
        Goto "#1"
      ]> $
      <[ "__cerb_continue2" :=
        locinfo: loc_156 ;
        LocInfoE loc_157 ("j") <-{ IntOp i32 }
          LocInfoE loc_158 ((LocInfoE loc_159 (use{IntOp i32} (LocInfoE loc_160 ("j")))) +{IntOp i32, IntOp i32} (i2v 1 i32)) ;
        locinfo: loc_152 ;
        Goto "#4"
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_closurecofix_shr]. *)
  Definition impl_rocq_closurecofix_shr (global_caml_alloc_shr global_caml_initialize : loc): function := {|
    f_args := [
      ("s", void*);
      ("nfunc", it_layout i32);
      ("nvars", it_layout i32);
      ("size", it_layout i32)
    ];
    f_local_vars := [
      ("j", it_layout i32)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_265 ;
        LocInfoE loc_380 ((LocInfoE loc_381 (!{PtrOp} (LocInfoE loc_382 ("s")))) at{struct_vm_state} "accu") <-{ IntOp i64 }
          LocInfoE loc_383 (Call (LocInfoE loc_385 (global_caml_alloc_shr)) [@{expr} LocInfoE loc_386 (UnOp (CastOp $ IntOp u64) (IntOp i32) (LocInfoE loc_386 (use{IntOp i32} (LocInfoE loc_387 ("size"))))) ;
          LocInfoE loc_388 (UnOp (CastOp $ IntOp u32) (IntOp i32) (LocInfoE loc_388 (i2v 247 i32))) ]) ;
        locinfo: loc_267 ;
        LocInfoE loc_378 ("j") <-{ IntOp i32 } LocInfoE loc_379 (i2v 0 i32) ;
        locinfo: loc_268 ;
        Goto "#1"
      ]> $
      <[ "#1" :=
        locinfo: loc_373 ;
        if{IntOp i32, None}: LocInfoE loc_373 ((LocInfoE loc_374 (use{IntOp i32} (LocInfoE loc_375 ("j")))) <{IntOp i32, IntOp i32, i32} (LocInfoE loc_376 (use{IntOp i32} (LocInfoE loc_377 ("nfunc")))))
        then
        locinfo: loc_342 ;
          Goto "#2"
        else
        locinfo: loc_269 ;
          Goto "#3"
      ]> $
      <[ "#2" :=
        locinfo: loc_342 ;
        expr: (LocInfoE loc_342 (Call (LocInfoE loc_351 (global_caml_initialize)) [@{expr} LocInfoE loc_352 (&(LocInfoE loc_354 ((LocInfoE loc_355 (UnOp (CastOp $ PtrOp) (IntOp i64) (LocInfoE loc_356 (use{IntOp i64} (LocInfoE loc_357 ((LocInfoE loc_358 (!{PtrOp} (LocInfoE loc_359 ("s")))) at{struct_vm_state} "accu")))))) at_offset{it_layout i64, PtrOp, IntOp i32} (LocInfoE loc_360 ((LocInfoE loc_361 (use{IntOp i32} (LocInfoE loc_362 ("j")))) +{IntOp i32, IntOp i32} (LocInfoE loc_363 (i2v 2 i32))))))) ;
        LocInfoE loc_364 (use{IntOp i64} (LocInfoE loc_366 ((LocInfoE loc_367 (!{PtrOp} (LocInfoE loc_368 ((LocInfoE loc_369 (!{PtrOp} (LocInfoE loc_370 ("s")))) at{struct_vm_state} "sp")))) at_offset{it_layout i64, PtrOp, IntOp i32} (LocInfoE loc_371 (use{IntOp i32} (LocInfoE loc_372 ("j"))))))) ])) ;
        locinfo: loc_343 ;
        Goto "__cerb_continue3"
      ]> $
      <[ "#3" :=
        locinfo: loc_269 ;
        expr: (LocInfoE loc_269 (Call (LocInfoE loc_319 (global_caml_initialize)) [@{expr} LocInfoE loc_320 (&(LocInfoE loc_322 ((LocInfoE loc_323 (UnOp (CastOp $ PtrOp) (IntOp i64) (LocInfoE loc_324 (use{IntOp i64} (LocInfoE loc_325 ((LocInfoE loc_326 (!{PtrOp} (LocInfoE loc_327 ("s")))) at{struct_vm_state} "accu")))))) at_offset{it_layout i64, PtrOp, IntOp i32} (LocInfoE loc_328 ((LocInfoE loc_329 (use{IntOp i32} (LocInfoE loc_330 ("size")))) -{IntOp i32, IntOp i32} (LocInfoE loc_331 (i2v 1 i32))))))) ;
        LocInfoE loc_332 (use{IntOp i64} (LocInfoE loc_334 ((LocInfoE loc_335 (!{PtrOp} (LocInfoE loc_336 ((LocInfoE loc_337 (!{PtrOp} (LocInfoE loc_338 ("s")))) at{struct_vm_state} "sp")))) at_offset{it_layout i64, PtrOp, IntOp i32} (LocInfoE loc_339 (use{IntOp i32} (LocInfoE loc_340 ("nfunc"))))))) ])) ;
        locinfo: loc_271 ;
        LocInfoE loc_313 ("j") <-{ IntOp i32 }
          LocInfoE loc_314 ((LocInfoE loc_315 (use{IntOp i32} (LocInfoE loc_316 ("nfunc")))) +{IntOp i32, IntOp i32} (LocInfoE loc_317 (i2v 1 i32))) ;
        locinfo: loc_272 ;
        Goto "#4"
      ]> $
      <[ "#4" :=
        locinfo: loc_305 ;
        if{IntOp i32, None}: LocInfoE loc_305 ((LocInfoE loc_306 (use{IntOp i32} (LocInfoE loc_307 ("j")))) ≤{IntOp i32, IntOp i32, i32} (LocInfoE loc_308 ((LocInfoE loc_309 (use{IntOp i32} (LocInfoE loc_310 ("nfunc")))) +{IntOp i32, IntOp i32} (LocInfoE loc_311 (use{IntOp i32} (LocInfoE loc_312 ("nvars")))))))
        then
        locinfo: loc_274 ;
          Goto "#5"
        else
        Goto "#6"
      ]> $
      <[ "#5" :=
        locinfo: loc_274 ;
        expr: (LocInfoE loc_274 (Call (LocInfoE loc_283 (global_caml_initialize)) [@{expr} LocInfoE loc_284 (&(LocInfoE loc_286 ((LocInfoE loc_287 (UnOp (CastOp $ PtrOp) (IntOp i64) (LocInfoE loc_288 (use{IntOp i64} (LocInfoE loc_289 ((LocInfoE loc_290 (!{PtrOp} (LocInfoE loc_291 ("s")))) at{struct_vm_state} "accu")))))) at_offset{it_layout i64, PtrOp, IntOp i32} (LocInfoE loc_292 ((LocInfoE loc_293 (use{IntOp i32} (LocInfoE loc_294 ("j")))) +{IntOp i32, IntOp i32} (LocInfoE loc_295 (i2v 1 i32))))))) ;
        LocInfoE loc_296 (use{IntOp i64} (LocInfoE loc_298 ((LocInfoE loc_299 (!{PtrOp} (LocInfoE loc_300 ((LocInfoE loc_301 (!{PtrOp} (LocInfoE loc_302 ("s")))) at{struct_vm_state} "sp")))) at_offset{it_layout i64, PtrOp, IntOp i32} (LocInfoE loc_303 (use{IntOp i32} (LocInfoE loc_304 ("j"))))))) ])) ;
        locinfo: loc_275 ;
        Goto "__cerb_continue4"
      ]> $
      <[ "#6" :=
        Return (VOID)
      ]> $
      <[ "__cerb_continue3" :=
        locinfo: loc_344 ;
        LocInfoE loc_345 ("j") <-{ IntOp i32 }
          LocInfoE loc_346 ((LocInfoE loc_347 (use{IntOp i32} (LocInfoE loc_348 ("j")))) +{IntOp i32, IntOp i32} (i2v 1 i32)) ;
        locinfo: loc_268 ;
        Goto "#1"
      ]> $
      <[ "__cerb_continue4" :=
        locinfo: loc_276 ;
        LocInfoE loc_277 ("j") <-{ IntOp i32 }
          LocInfoE loc_278 ((LocInfoE loc_279 (use{IntOp i32} (LocInfoE loc_280 ("j")))) +{IntOp i32, IntOp i32} (i2v 1 i32)) ;
        locinfo: loc_272 ;
        Goto "#4"
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_closurecofix_clos]. *)
  Definition impl_rocq_closurecofix_clos (global_rocq_closurecofix_shr global_rocq_closurecofix_small : loc): function := {|
    f_args := [
      ("s", void*);
      ("nfunc", it_layout i32);
      ("nvars", it_layout i32);
      ("size", it_layout i32);
      ("i", it_layout i32)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_456 ;
        if{IntOp i32, Some "#1"}: LocInfoE loc_456 ((LocInfoE loc_457 (use{IntOp i32} (LocInfoE loc_458 ("size")))) ≤{IntOp i32, IntOp i32, i32} (LocInfoE loc_459 (i2v 256 i32)))
        then
        locinfo: loc_433 ;
          Goto "#2"
        else
        locinfo: loc_445 ;
          Goto "#3"
      ]> $
      <[ "#1" :=
        locinfo: loc_392 ;
        LocInfoE loc_410 ((LocInfoE loc_411 (UnOp (CastOp $ PtrOp) (IntOp i64) (LocInfoE loc_412 (use{IntOp i64} (LocInfoE loc_413 ((LocInfoE loc_414 (!{PtrOp} (LocInfoE loc_415 ("s")))) at{struct_vm_state} "accu")))))) at_offset{it_layout i64, PtrOp, IntOp i32} (LocInfoE loc_416 (i2v 0 i32))) <-{ IntOp i64 }
          LocInfoE loc_417 (UnOp (CastOp $ IntOp i64) (PtrOp) (LocInfoE loc_418 ((LocInfoE loc_419 (use{PtrOp} (LocInfoE loc_420 ((LocInfoE loc_421 (!{PtrOp} (LocInfoE loc_422 ("s")))) at{struct_vm_state} "pc")))) at_offset{it_layout i32, PtrOp, IntOp i32} (LocInfoE loc_423 (use{IntOp i32} (LocInfoE loc_425 ((LocInfoE loc_426 (!{PtrOp} (LocInfoE loc_427 ((LocInfoE loc_428 (!{PtrOp} (LocInfoE loc_429 ("s")))) at{struct_vm_state} "pc")))) at_offset{it_layout i32, PtrOp, IntOp i32} (LocInfoE loc_430 (use{IntOp i32} (LocInfoE loc_431 ("i"))))))))))) ;
        locinfo: loc_393 ;
        LocInfoE loc_395 ((LocInfoE loc_396 (UnOp (CastOp $ PtrOp) (IntOp i64) (LocInfoE loc_397 (use{IntOp i64} (LocInfoE loc_398 ((LocInfoE loc_399 (!{PtrOp} (LocInfoE loc_400 ("s")))) at{struct_vm_state} "accu")))))) at_offset{it_layout i64, PtrOp, IntOp i32} (LocInfoE loc_401 (i2v 1 i32))) <-{ IntOp i64 }
          LocInfoE loc_402 ((LocInfoE loc_403 (UnOp (CastOp $ IntOp i64) (IntOp u64) (LocInfoE loc_404 ((LocInfoE loc_405 (UnOp (CastOp $ IntOp u64) (IntOp i32) (LocInfoE loc_406 (i2v 2 i32)))) <<{IntOp u64, IntOp u64} (LocInfoE loc_407 (UnOp (CastOp $ IntOp u64) (IntOp i32) (LocInfoE loc_407 (i2v 1 i32)))))))) +{IntOp i64, IntOp i64} (LocInfoE loc_408 (UnOp (CastOp $ IntOp i64) (IntOp i32) (LocInfoE loc_408 (i2v 1 i32))))) ;
        Return (VOID)
      ]> $
      <[ "#2" :=
        locinfo: loc_433 ;
        expr: (LocInfoE loc_433 (Call (LocInfoE loc_435 (global_rocq_closurecofix_small)) [@{expr} LocInfoE loc_436 (use{PtrOp} (LocInfoE loc_437 ("s"))) ;
        LocInfoE loc_438 (use{IntOp i32} (LocInfoE loc_439 ("nfunc"))) ;
        LocInfoE loc_440 (use{IntOp i32} (LocInfoE loc_441 ("nvars"))) ;
        LocInfoE loc_442 (use{IntOp i32} (LocInfoE loc_443 ("size"))) ])) ;
        locinfo: loc_392 ;
        Goto "#1"
      ]> $
      <[ "#3" :=
        locinfo: loc_445 ;
        expr: (LocInfoE loc_445 (Call (LocInfoE loc_447 (global_rocq_closurecofix_shr)) [@{expr} LocInfoE loc_448 (use{PtrOp} (LocInfoE loc_449 ("s"))) ;
        LocInfoE loc_450 (use{IntOp i32} (LocInfoE loc_451 ("nfunc"))) ;
        LocInfoE loc_452 (use{IntOp i32} (LocInfoE loc_453 ("nvars"))) ;
        LocInfoE loc_454 (use{IntOp i32} (LocInfoE loc_455 ("size"))) ])) ;
        locinfo: loc_392 ;
        Goto "#1"
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_closurecofix_fun]. *)
  Definition impl_rocq_closurecofix_fun (global_caml_modify global_rocq_alloc_small global_rocq_closurecofix_clos : loc): function := {|
    f_args := [
      ("s", void*);
      ("nfunc", it_layout i32);
      ("nvars", it_layout i32);
      ("size", it_layout i32);
      ("i", it_layout i32)
    ];
    f_local_vars := [
      ("block", it_layout i64)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_463 ;
        expr: (LocInfoE loc_463 (Call (LocInfoE loc_504 (global_rocq_closurecofix_clos)) [@{expr} LocInfoE loc_505 (use{PtrOp} (LocInfoE loc_506 ("s"))) ;
        LocInfoE loc_507 (use{IntOp i32} (LocInfoE loc_508 ("nfunc"))) ;
        LocInfoE loc_509 (use{IntOp i32} (LocInfoE loc_510 ("nvars"))) ;
        LocInfoE loc_511 (use{IntOp i32} (LocInfoE loc_512 ("size"))) ;
        LocInfoE loc_513 (use{IntOp i32} (LocInfoE loc_514 ("i"))) ])) ;
        locinfo: loc_464 ;
        LocInfoE loc_495 ("block") <-{ IntOp i64 }
          LocInfoE loc_496 (Call (LocInfoE loc_498 (global_rocq_alloc_small)) [@{expr} LocInfoE loc_499 (use{PtrOp} (LocInfoE loc_500 ("s"))) ;
          LocInfoE loc_501 (UnOp (CastOp $ IntOp u64) (IntOp i32) (LocInfoE loc_501 (i2v 1 i32))) ;
          LocInfoE loc_502 (UnOp (CastOp $ IntOp u32) (IntOp i32) (LocInfoE loc_502 (i2v 6 i32))) ]) ;
        locinfo: loc_465 ;
        LocInfoE loc_486 ((LocInfoE loc_487 (UnOp (CastOp $ PtrOp) (IntOp i64) (LocInfoE loc_488 (use{IntOp i64} (LocInfoE loc_489 ("block")))))) at_offset{it_layout i64, PtrOp, IntOp i32} (LocInfoE loc_490 (i2v 0 i32))) <-{ IntOp i64 }
          LocInfoE loc_491 (use{IntOp i64} (LocInfoE loc_492 ((LocInfoE loc_493 (!{PtrOp} (LocInfoE loc_494 ("s")))) at{struct_vm_state} "accu"))) ;
        locinfo: loc_466 ;
        expr: (LocInfoE loc_466 (Call (LocInfoE loc_468 (global_caml_modify)) [@{expr} LocInfoE loc_469 (&(LocInfoE loc_471 ((LocInfoE loc_472 (UnOp (CastOp $ PtrOp) (IntOp i64) (LocInfoE loc_473 (use{IntOp i64} (LocInfoE loc_475 ((LocInfoE loc_476 (!{PtrOp} (LocInfoE loc_477 ((LocInfoE loc_478 (!{PtrOp} (LocInfoE loc_479 ("s")))) at{struct_vm_state} "sp")))) at_offset{it_layout i64, PtrOp, IntOp i32} (LocInfoE loc_480 (use{IntOp i32} (LocInfoE loc_481 ("i")))))))))) at_offset{it_layout i64, PtrOp, IntOp i32} (LocInfoE loc_482 (i2v 2 i32))))) ;
        LocInfoE loc_483 (use{IntOp i64} (LocInfoE loc_484 ("block"))) ])) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_closurecofix_funs]. *)
  Definition impl_rocq_closurecofix_funs (global_rocq_closurecofix_fun : loc): function := {|
    f_args := [
      ("s", void*);
      ("nfunc", it_layout i32);
      ("nvars", it_layout i32);
      ("size", it_layout i32)
    ];
    f_local_vars := [
      ("i", it_layout i32)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_519 ;
        LocInfoE loc_543 ("i") <-{ IntOp i32 } LocInfoE loc_544 (i2v 0 i32) ;
        locinfo: loc_520 ;
        Goto "#1"
      ]> $
      <[ "#1" :=
        locinfo: loc_538 ;
        if{IntOp i32, None}: LocInfoE loc_538 ((LocInfoE loc_539 (use{IntOp i32} (LocInfoE loc_540 ("i")))) <{IntOp i32, IntOp i32, i32} (LocInfoE loc_541 (use{IntOp i32} (LocInfoE loc_542 ("nfunc")))))
        then
        locinfo: loc_522 ;
          Goto "#2"
        else
        Goto "#3"
      ]> $
      <[ "#2" :=
        locinfo: loc_522 ;
        expr: (LocInfoE loc_522 (Call (LocInfoE loc_527 (global_rocq_closurecofix_fun)) [@{expr} LocInfoE loc_528 (use{PtrOp} (LocInfoE loc_529 ("s"))) ;
        LocInfoE loc_530 (use{IntOp i32} (LocInfoE loc_531 ("nfunc"))) ;
        LocInfoE loc_532 (use{IntOp i32} (LocInfoE loc_533 ("nvars"))) ;
        LocInfoE loc_534 (use{IntOp i32} (LocInfoE loc_535 ("size"))) ;
        LocInfoE loc_536 (use{IntOp i32} (LocInfoE loc_537 ("i"))) ])) ;
        locinfo: loc_523 ;
        Goto "__cerb_continue5"
      ]> $
      <[ "#3" :=
        Return (VOID)
      ]> $
      <[ "__cerb_continue5" :=
        locinfo: loc_524 ;
        LocInfoE loc_525 ("i") <-{ IntOp i32 }
          LocInfoE loc_524 ((LocInfoE loc_524 (use{IntOp i32} (LocInfoE loc_525 ("i")))) +{IntOp i32, IntOp i32} (LocInfoE loc_524 (i2v 1 i32))) ;
        locinfo: loc_520 ;
        Goto "#1"
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_closurecofix_rest]. *)
  Definition impl_rocq_closurecofix_rest (global_rocq_closurecofix_accus global_rocq_closurecofix_funs global_rocq_closurerec_types : loc): function := {|
    f_args := [
      ("s", void*);
      ("nfunc", it_layout i32);
      ("nvars", it_layout i32);
      ("start", it_layout i32)
    ];
    f_local_vars := [
      ("size", it_layout i32);
      ("p", void*)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_549 ;
        expr: (LocInfoE loc_549 (Call (LocInfoE loc_649 (global_rocq_closurerec_types)) [@{expr} LocInfoE loc_650 (use{PtrOp} (LocInfoE loc_651 ("s"))) ;
        LocInfoE loc_652 (use{IntOp i32} (LocInfoE loc_653 ("nfunc"))) ])) ;
        locinfo: loc_550 ;
        LocInfoE loc_638 ((LocInfoE loc_639 (!{PtrOp} (LocInfoE loc_640 ("s")))) at{struct_vm_state} "pc") <-{ PtrOp }
          LocInfoE loc_641 ((LocInfoE loc_642 (use{PtrOp} (LocInfoE loc_643 ((LocInfoE loc_644 (!{PtrOp} (LocInfoE loc_645 ("s")))) at{struct_vm_state} "pc")))) at_offset{it_layout i32, PtrOp, IntOp i32} (LocInfoE loc_646 (use{IntOp i32} (LocInfoE loc_647 ("nfunc"))))) ;
        locinfo: loc_551 ;
        LocInfoE loc_629 ((LocInfoE loc_630 (!{PtrOp} (LocInfoE loc_631 ("s")))) at{struct_vm_state} "sp") <-{ PtrOp }
          LocInfoE loc_632 ((LocInfoE loc_633 (use{PtrOp} (LocInfoE loc_634 ((LocInfoE loc_635 (!{PtrOp} (LocInfoE loc_636 ("s")))) at{struct_vm_state} "sp")))) at_neg_offset{it_layout i64, PtrOp, IntOp i32} (LocInfoE loc_637 (i2v 1 i32))) ;
        locinfo: loc_552 ;
        LocInfoE loc_621 (!{PtrOp} (LocInfoE loc_622 ((LocInfoE loc_623 (!{PtrOp} (LocInfoE loc_624 ("s")))) at{struct_vm_state} "sp"))) <-{ IntOp i64 }
          LocInfoE loc_625 (use{IntOp i64} (LocInfoE loc_626 ((LocInfoE loc_627 (!{PtrOp} (LocInfoE loc_628 ("s")))) at{struct_vm_state} "accu"))) ;
        locinfo: loc_553 ;
        expr: (LocInfoE loc_553 (Call (LocInfoE loc_615 (global_rocq_closurecofix_accus)) [@{expr} LocInfoE loc_616 (use{PtrOp} (LocInfoE loc_617 ("s"))) ;
        LocInfoE loc_618 (use{IntOp i32} (LocInfoE loc_619 ("nfunc"))) ])) ;
        locinfo: loc_554 ;
        LocInfoE loc_606 ("size") <-{ IntOp i32 }
          LocInfoE loc_607 ((LocInfoE loc_608 ((LocInfoE loc_609 (use{IntOp i32} (LocInfoE loc_610 ("nfunc")))) +{IntOp i32, IntOp i32} (LocInfoE loc_611 (use{IntOp i32} (LocInfoE loc_612 ("nvars")))))) +{IntOp i32, IntOp i32} (LocInfoE loc_613 (i2v 3 i32))) ;
        locinfo: loc_555 ;
        expr: (LocInfoE loc_555 (Call (LocInfoE loc_597 (global_rocq_closurecofix_funs)) [@{expr} LocInfoE loc_598 (use{PtrOp} (LocInfoE loc_599 ("s"))) ;
        LocInfoE loc_600 (use{IntOp i32} (LocInfoE loc_601 ("nfunc"))) ;
        LocInfoE loc_602 (use{IntOp i32} (LocInfoE loc_603 ("nvars"))) ;
        LocInfoE loc_604 (use{IntOp i32} (LocInfoE loc_605 ("size"))) ])) ;
        locinfo: loc_556 ;
        LocInfoE loc_586 ((LocInfoE loc_587 (!{PtrOp} (LocInfoE loc_588 ("s")))) at{struct_vm_state} "pc") <-{ PtrOp }
          LocInfoE loc_589 ((LocInfoE loc_590 (use{PtrOp} (LocInfoE loc_591 ((LocInfoE loc_592 (!{PtrOp} (LocInfoE loc_593 ("s")))) at{struct_vm_state} "pc")))) at_offset{it_layout i32, PtrOp, IntOp i32} (LocInfoE loc_594 (use{IntOp i32} (LocInfoE loc_595 ("nfunc"))))) ;
        locinfo: loc_557 ;
        LocInfoE loc_574 ((LocInfoE loc_575 (!{PtrOp} (LocInfoE loc_576 ("s")))) at{struct_vm_state} "accu") <-{ IntOp i64 }
          LocInfoE loc_577 (use{IntOp i64} (LocInfoE loc_579 ((LocInfoE loc_580 (!{PtrOp} (LocInfoE loc_581 ((LocInfoE loc_582 (!{PtrOp} (LocInfoE loc_583 ("s")))) at{struct_vm_state} "sp")))) at_offset{it_layout i64, PtrOp, IntOp i32} (LocInfoE loc_584 (use{IntOp i32} (LocInfoE loc_585 ("start"))))))) ;
        locinfo: loc_558 ;
        LocInfoE loc_559 ((LocInfoE loc_560 (!{PtrOp} (LocInfoE loc_561 ("s")))) at{struct_vm_state} "sp") <-{ PtrOp }
          LocInfoE loc_562 ((LocInfoE loc_563 ((LocInfoE loc_564 ((LocInfoE loc_565 (use{PtrOp} (LocInfoE loc_566 ((LocInfoE loc_567 (!{PtrOp} (LocInfoE loc_568 ("s")))) at{struct_vm_state} "sp")))) at_offset{it_layout i64, PtrOp, IntOp i32} (LocInfoE loc_569 (use{IntOp i32} (LocInfoE loc_570 ("nfunc")))))) at_offset{it_layout i64, PtrOp, IntOp i32} (LocInfoE loc_571 (i2v 1 i32)))) at_offset{it_layout i64, PtrOp, IntOp i32} (LocInfoE loc_572 (use{IntOp i32} (LocInfoE loc_573 ("nvars"))))) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [step_CLOSURECOFIX]. *)
  Definition impl_step_CLOSURECOFIX (global_rocq_closurecofix_rest : loc): function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
      ("i", it_layout i32);
      ("size", it_layout i32);
      ("start", it_layout i32);
      ("nvars", it_layout i32);
      ("j", it_layout i32);
      ("p", void*);
      ("nfunc", it_layout i32)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        "nfunc" <-{ IntOp i32 }
          LocInfoE loc_729 (use{IntOp i32} (LocInfoE loc_731 (!{PtrOp} (LocInfoE loc_732 ((LocInfoE loc_733 (!{PtrOp} (LocInfoE loc_734 ("s")))) at{struct_vm_state} "pc"))))) ;
        locinfo: loc_657 ;
        LocInfoE loc_726 ((LocInfoE loc_727 (!{PtrOp} (LocInfoE loc_728 ("s")))) at{struct_vm_state} "pc") <-{ PtrOp }
          LocInfoE loc_657 ((LocInfoE loc_657 (use{PtrOp} (LocInfoE loc_726 ((LocInfoE loc_727 (!{PtrOp} (LocInfoE loc_728 ("s")))) at{struct_vm_state} "pc")))) at_offset{it_layout i32, PtrOp, IntOp i32} (LocInfoE loc_657 (i2v 1 i32))) ;
        "nvars" <-{ IntOp i32 }
          LocInfoE loc_718 (use{IntOp i32} (LocInfoE loc_720 (!{PtrOp} (LocInfoE loc_721 ((LocInfoE loc_722 (!{PtrOp} (LocInfoE loc_723 ("s")))) at{struct_vm_state} "pc"))))) ;
        locinfo: loc_659 ;
        LocInfoE loc_715 ((LocInfoE loc_716 (!{PtrOp} (LocInfoE loc_717 ("s")))) at{struct_vm_state} "pc") <-{ PtrOp }
          LocInfoE loc_659 ((LocInfoE loc_659 (use{PtrOp} (LocInfoE loc_715 ((LocInfoE loc_716 (!{PtrOp} (LocInfoE loc_717 ("s")))) at{struct_vm_state} "pc")))) at_offset{it_layout i32, PtrOp, IntOp i32} (LocInfoE loc_659 (i2v 1 i32))) ;
        "start" <-{ IntOp i32 }
          LocInfoE loc_707 (use{IntOp i32} (LocInfoE loc_709 (!{PtrOp} (LocInfoE loc_710 ((LocInfoE loc_711 (!{PtrOp} (LocInfoE loc_712 ("s")))) at{struct_vm_state} "pc"))))) ;
        locinfo: loc_661 ;
        LocInfoE loc_704 ((LocInfoE loc_705 (!{PtrOp} (LocInfoE loc_706 ("s")))) at{struct_vm_state} "pc") <-{ PtrOp }
          LocInfoE loc_661 ((LocInfoE loc_661 (use{PtrOp} (LocInfoE loc_704 ((LocInfoE loc_705 (!{PtrOp} (LocInfoE loc_706 ("s")))) at{struct_vm_state} "pc")))) at_offset{it_layout i32, PtrOp, IntOp i32} (LocInfoE loc_661 (i2v 1 i32))) ;
        locinfo: loc_700 ;
        if{IntOp i32, Some "#1"}: LocInfoE loc_700 ((LocInfoE loc_701 (use{IntOp i32} (LocInfoE loc_702 ("nvars")))) >{IntOp i32, IntOp i32, i32} (LocInfoE loc_703 (i2v 0 i32)))
        then
        locinfo: loc_679 ;
          Goto "#2"
        else
        locinfo: loc_666 ;
          Goto "#3"
      ]> $
      <[ "#1" :=
        locinfo: loc_666 ;
        expr: (LocInfoE loc_666 (Call (LocInfoE loc_669 (global_rocq_closurecofix_rest)) [@{expr} LocInfoE loc_670 (use{PtrOp} (LocInfoE loc_671 ("s"))) ;
        LocInfoE loc_672 (use{IntOp i32} (LocInfoE loc_673 ("nfunc"))) ;
        LocInfoE loc_674 (use{IntOp i32} (LocInfoE loc_675 ("nvars"))) ;
        LocInfoE loc_676 (use{IntOp i32} (LocInfoE loc_677 ("start"))) ])) ;
        Return (VOID)
      ]> $
      <[ "#2" :=
        locinfo: loc_679 ;
        LocInfoE loc_690 ((LocInfoE loc_691 (!{PtrOp} (LocInfoE loc_692 ("s")))) at{struct_vm_state} "sp") <-{ PtrOp }
          LocInfoE loc_693 ((LocInfoE loc_694 (use{PtrOp} (LocInfoE loc_695 ((LocInfoE loc_696 (!{PtrOp} (LocInfoE loc_697 ("s")))) at{struct_vm_state} "sp")))) at_neg_offset{it_layout i64, PtrOp, IntOp i32} (LocInfoE loc_698 (i2v 1 i32))) ;
        locinfo: loc_680 ;
        LocInfoE loc_682 (!{PtrOp} (LocInfoE loc_683 ((LocInfoE loc_684 (!{PtrOp} (LocInfoE loc_685 ("s")))) at{struct_vm_state} "sp"))) <-{ IntOp i64 }
          LocInfoE loc_686 (use{IntOp i64} (LocInfoE loc_687 ((LocInfoE loc_688 (!{PtrOp} (LocInfoE loc_689 ("s")))) at{struct_vm_state} "accu"))) ;
        locinfo: loc_666 ;
        Goto "#1"
      ]> $
      <[ "#3" :=
        locinfo: loc_666 ;
        Goto "#1"
      ]> $∅
    )%E
  |}.
End code.
