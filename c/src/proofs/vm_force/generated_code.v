From caesium Require Export notation.
From caesium Require Import tactics.
From refinedc.typing Require Import annotations.
Set Default Proof Using "Type".

(* Generated from [c/src/vm_force.c]. *)
Section code.
  Definition file_0 : string := "c/src/vm_force.c".
  Definition file_1 : string := "/Users/bgregoir/gitolite/vmc/_opam/lib/refinedc/include/refinedc.h".
  Definition loc_2 : location_info := LocationInfo file_1 142 2 142 47.
  Definition loc_3 : location_info := LocationInfo file_1 142 9 142 46.
  Definition loc_4 : location_info := LocationInfo file_1 142 9 142 32.
  Definition loc_5 : location_info := LocationInfo file_1 142 33 142 37.
  Definition loc_6 : location_info := LocationInfo file_1 142 33 142 37.
  Definition loc_7 : location_info := LocationInfo file_1 142 39 142 45.
  Definition loc_8 : location_info := LocationInfo file_1 142 39 142 45.
  Definition loc_11 : location_info := LocationInfo file_0 606 8 606 19.
  Definition loc_12 : location_info := LocationInfo file_0 608 8 608 38.
  Definition loc_13 : location_info := LocationInfo file_0 610 8 610 34.
  Definition loc_14 : location_info := LocationInfo file_0 623 8 623 82.
  Definition loc_15 : location_info := LocationInfo file_0 623 13 623 18.
  Definition loc_16 : location_info := LocationInfo file_0 623 8 623 82.
  Definition loc_17 : location_info := LocationInfo file_0 623 8 623 82.
  Definition loc_18 : location_info := LocationInfo file_0 623 36 623 82.
  Definition loc_19 : location_info := LocationInfo file_0 623 8 623 82.
  Definition loc_20 : location_info := LocationInfo file_0 623 31 623 34.
  Definition loc_21 : location_info := LocationInfo file_0 623 31 623 32.
  Definition loc_22 : location_info := LocationInfo file_0 623 36 623 46.
  Definition loc_23 : location_info := LocationInfo file_0 623 36 623 46.
  Definition loc_24 : location_info := LocationInfo file_0 623 36 623 43.
  Definition loc_25 : location_info := LocationInfo file_0 623 36 623 43.
  Definition loc_26 : location_info := LocationInfo file_0 623 37 623 38.
  Definition loc_27 : location_info := LocationInfo file_0 623 37 623 38.
  Definition loc_28 : location_info := LocationInfo file_0 623 44 623 45.
  Definition loc_29 : location_info := LocationInfo file_0 623 44 623 45.
  Definition loc_30 : location_info := LocationInfo file_0 623 49 623 81.
  Definition loc_31 : location_info := LocationInfo file_0 623 49 623 81.
  Definition loc_32 : location_info := LocationInfo file_0 623 49 623 81.
  Definition loc_33 : location_info := LocationInfo file_0 623 50 623 72.
  Definition loc_34 : location_info := LocationInfo file_0 623 60 623 71.
  Definition loc_35 : location_info := LocationInfo file_0 623 60 623 71.
  Definition loc_36 : location_info := LocationInfo file_0 623 62 623 63.
  Definition loc_37 : location_info := LocationInfo file_0 623 62 623 63.
  Definition loc_38 : location_info := LocationInfo file_0 623 74 623 79.
  Definition loc_39 : location_info := LocationInfo file_0 623 74 623 75.
  Definition loc_40 : location_info := LocationInfo file_0 623 74 623 75.
  Definition loc_41 : location_info := LocationInfo file_0 623 78 623 79.
  Definition loc_42 : location_info := LocationInfo file_0 623 20 623 29.
  Definition loc_43 : location_info := LocationInfo file_0 623 20 623 21.
  Definition loc_44 : location_info := LocationInfo file_0 623 20 623 21.
  Definition loc_45 : location_info := LocationInfo file_0 623 24 623 29.
  Definition loc_46 : location_info := LocationInfo file_0 623 24 623 29.
  Definition loc_47 : location_info := LocationInfo file_0 623 13 623 14.
  Definition loc_48 : location_info := LocationInfo file_0 623 17 623 18.
  Definition loc_49 : location_info := LocationInfo file_0 610 8 610 15.
  Definition loc_50 : location_info := LocationInfo file_0 610 9 610 10.
  Definition loc_51 : location_info := LocationInfo file_0 610 9 610 10.
  Definition loc_52 : location_info := LocationInfo file_0 610 18 610 33.
  Definition loc_53 : location_info := LocationInfo file_0 610 18 610 25.
  Definition loc_54 : location_info := LocationInfo file_0 610 18 610 25.
  Definition loc_55 : location_info := LocationInfo file_0 610 19 610 20.
  Definition loc_56 : location_info := LocationInfo file_0 610 19 610 20.
  Definition loc_57 : location_info := LocationInfo file_0 610 28 610 33.
  Definition loc_58 : location_info := LocationInfo file_0 610 28 610 33.
  Definition loc_59 : location_info := LocationInfo file_0 608 8 608 25.
  Definition loc_60 : location_info := LocationInfo file_0 608 8 608 25.
  Definition loc_61 : location_info := LocationInfo file_0 608 26 608 27.
  Definition loc_62 : location_info := LocationInfo file_0 608 26 608 27.
  Definition loc_63 : location_info := LocationInfo file_0 608 29 608 36.
  Definition loc_64 : location_info := LocationInfo file_0 608 29 608 34.
  Definition loc_65 : location_info := LocationInfo file_0 608 29 608 34.
  Definition loc_66 : location_info := LocationInfo file_0 608 35 608 36.
  Definition loc_69 : location_info := LocationInfo file_0 629 12 629 34.
  Definition loc_70 : location_info := LocationInfo file_0 630 12 630 22.
  Definition loc_71 : location_info := LocationInfo file_0 632 12 632 59.
  Definition loc_72 : location_info := LocationInfo file_0 633 12 633 34.
  Definition loc_73 : location_info := LocationInfo file_0 634 12 634 52.
  Definition loc_74 : location_info := LocationInfo file_0 635 12 635 35.
  Definition loc_75 : location_info := LocationInfo file_0 636 12 636 76.
  Definition loc_76 : location_info := LocationInfo file_0 636 12 636 22.
  Definition loc_77 : location_info := LocationInfo file_0 636 12 636 22.
  Definition loc_78 : location_info := LocationInfo file_0 636 12 636 19.
  Definition loc_79 : location_info := LocationInfo file_0 636 12 636 19.
  Definition loc_80 : location_info := LocationInfo file_0 636 13 636 14.
  Definition loc_81 : location_info := LocationInfo file_0 636 13 636 14.
  Definition loc_82 : location_info := LocationInfo file_0 636 20 636 21.
  Definition loc_83 : location_info := LocationInfo file_0 636 25 636 75.
  Definition loc_84 : location_info := LocationInfo file_0 636 26 636 70.
  Definition loc_85 : location_info := LocationInfo file_0 636 35 636 70.
  Definition loc_86 : location_info := LocationInfo file_0 636 37 636 63.
  Definition loc_87 : location_info := LocationInfo file_0 636 46 636 63.
  Definition loc_88 : location_info := LocationInfo file_0 636 46 636 63.
  Definition loc_89 : location_info := LocationInfo file_0 636 48 636 49.
  Definition loc_90 : location_info := LocationInfo file_0 636 48 636 49.
  Definition loc_91 : location_info := LocationInfo file_0 636 67 636 68.
  Definition loc_92 : location_info := LocationInfo file_0 636 73 636 74.
  Definition loc_93 : location_info := LocationInfo file_0 635 12 635 21.
  Definition loc_94 : location_info := LocationInfo file_0 635 13 635 14.
  Definition loc_95 : location_info := LocationInfo file_0 635 13 635 14.
  Definition loc_96 : location_info := LocationInfo file_0 635 24 635 34.
  Definition loc_97 : location_info := LocationInfo file_0 635 24 635 34.
  Definition loc_98 : location_info := LocationInfo file_0 635 24 635 34.
  Definition loc_99 : location_info := LocationInfo file_0 635 24 635 31.
  Definition loc_100 : location_info := LocationInfo file_0 635 24 635 31.
  Definition loc_101 : location_info := LocationInfo file_0 635 25 635 26.
  Definition loc_102 : location_info := LocationInfo file_0 635 25 635 26.
  Definition loc_103 : location_info := LocationInfo file_0 635 32 635 33.
  Definition loc_104 : location_info := LocationInfo file_0 634 12 634 20.
  Definition loc_105 : location_info := LocationInfo file_0 634 13 634 14.
  Definition loc_106 : location_info := LocationInfo file_0 634 13 634 14.
  Definition loc_107 : location_info := LocationInfo file_0 634 23 634 51.
  Definition loc_108 : location_info := LocationInfo file_0 634 23 634 51.
  Definition loc_109 : location_info := LocationInfo file_0 634 23 634 51.
  Definition loc_110 : location_info := LocationInfo file_0 634 24 634 46.
  Definition loc_111 : location_info := LocationInfo file_0 634 34 634 45.
  Definition loc_112 : location_info := LocationInfo file_0 634 34 634 45.
  Definition loc_113 : location_info := LocationInfo file_0 634 36 634 37.
  Definition loc_114 : location_info := LocationInfo file_0 634 36 634 37.
  Definition loc_115 : location_info := LocationInfo file_0 634 48 634 49.
  Definition loc_116 : location_info := LocationInfo file_0 633 12 633 22.
  Definition loc_117 : location_info := LocationInfo file_0 633 12 633 22.
  Definition loc_118 : location_info := LocationInfo file_0 633 12 633 19.
  Definition loc_119 : location_info := LocationInfo file_0 633 12 633 19.
  Definition loc_120 : location_info := LocationInfo file_0 633 13 633 14.
  Definition loc_121 : location_info := LocationInfo file_0 633 13 633 14.
  Definition loc_122 : location_info := LocationInfo file_0 633 20 633 21.
  Definition loc_123 : location_info := LocationInfo file_0 633 25 633 33.
  Definition loc_124 : location_info := LocationInfo file_0 633 25 633 33.
  Definition loc_125 : location_info := LocationInfo file_0 633 26 633 27.
  Definition loc_126 : location_info := LocationInfo file_0 633 26 633 27.
  Definition loc_127 : location_info := LocationInfo file_0 632 12 632 22.
  Definition loc_128 : location_info := LocationInfo file_0 632 12 632 22.
  Definition loc_129 : location_info := LocationInfo file_0 632 12 632 19.
  Definition loc_130 : location_info := LocationInfo file_0 632 12 632 19.
  Definition loc_131 : location_info := LocationInfo file_0 632 13 632 14.
  Definition loc_132 : location_info := LocationInfo file_0 632 13 632 14.
  Definition loc_133 : location_info := LocationInfo file_0 632 20 632 21.
  Definition loc_134 : location_info := LocationInfo file_0 632 25 632 58.
  Definition loc_135 : location_info := LocationInfo file_0 632 26 632 53.
  Definition loc_136 : location_info := LocationInfo file_0 632 33 632 53.
  Definition loc_137 : location_info := LocationInfo file_0 632 34 632 41.
  Definition loc_138 : location_info := LocationInfo file_0 632 34 632 41.
  Definition loc_139 : location_info := LocationInfo file_0 632 35 632 36.
  Definition loc_140 : location_info := LocationInfo file_0 632 35 632 36.
  Definition loc_141 : location_info := LocationInfo file_0 632 44 632 52.
  Definition loc_142 : location_info := LocationInfo file_0 632 44 632 52.
  Definition loc_143 : location_info := LocationInfo file_0 632 45 632 52.
  Definition loc_144 : location_info := LocationInfo file_0 632 45 632 52.
  Definition loc_145 : location_info := LocationInfo file_0 632 46 632 47.
  Definition loc_146 : location_info := LocationInfo file_0 632 46 632 47.
  Definition loc_147 : location_info := LocationInfo file_0 632 56 632 57.
  Definition loc_148 : location_info := LocationInfo file_0 630 12 630 19.
  Definition loc_149 : location_info := LocationInfo file_0 630 13 630 14.
  Definition loc_150 : location_info := LocationInfo file_0 630 13 630 14.
  Definition loc_151 : location_info := LocationInfo file_0 629 12 629 19.
  Definition loc_152 : location_info := LocationInfo file_0 629 13 629 14.
  Definition loc_153 : location_info := LocationInfo file_0 629 13 629 14.
  Definition loc_154 : location_info := LocationInfo file_0 629 22 629 33.
  Definition loc_155 : location_info := LocationInfo file_0 629 22 629 29.
  Definition loc_156 : location_info := LocationInfo file_0 629 22 629 29.
  Definition loc_157 : location_info := LocationInfo file_0 629 23 629 24.
  Definition loc_158 : location_info := LocationInfo file_0 629 23 629 24.
  Definition loc_159 : location_info := LocationInfo file_0 629 32 629 33.
  Definition loc_162 : location_info := LocationInfo file_0 677 14 677 36.
  Definition loc_163 : location_info := LocationInfo file_0 679 14 679 54.
  Definition loc_164 : location_info := LocationInfo file_0 680 14 680 36.
  Definition loc_165 : location_info := LocationInfo file_0 681 14 681 54.
  Definition loc_166 : location_info := LocationInfo file_0 682 14 682 37.
  Definition loc_167 : location_info := LocationInfo file_0 683 14 683 78.
  Definition loc_168 : location_info := LocationInfo file_0 683 14 683 24.
  Definition loc_169 : location_info := LocationInfo file_0 683 14 683 24.
  Definition loc_170 : location_info := LocationInfo file_0 683 14 683 21.
  Definition loc_171 : location_info := LocationInfo file_0 683 14 683 21.
  Definition loc_172 : location_info := LocationInfo file_0 683 15 683 16.
  Definition loc_173 : location_info := LocationInfo file_0 683 15 683 16.
  Definition loc_174 : location_info := LocationInfo file_0 683 22 683 23.
  Definition loc_175 : location_info := LocationInfo file_0 683 27 683 77.
  Definition loc_176 : location_info := LocationInfo file_0 683 28 683 72.
  Definition loc_177 : location_info := LocationInfo file_0 683 37 683 72.
  Definition loc_178 : location_info := LocationInfo file_0 683 39 683 65.
  Definition loc_179 : location_info := LocationInfo file_0 683 48 683 65.
  Definition loc_180 : location_info := LocationInfo file_0 683 48 683 65.
  Definition loc_181 : location_info := LocationInfo file_0 683 50 683 51.
  Definition loc_182 : location_info := LocationInfo file_0 683 50 683 51.
  Definition loc_183 : location_info := LocationInfo file_0 683 69 683 70.
  Definition loc_184 : location_info := LocationInfo file_0 683 75 683 76.
  Definition loc_185 : location_info := LocationInfo file_0 682 14 682 23.
  Definition loc_186 : location_info := LocationInfo file_0 682 15 682 16.
  Definition loc_187 : location_info := LocationInfo file_0 682 15 682 16.
  Definition loc_188 : location_info := LocationInfo file_0 682 26 682 36.
  Definition loc_189 : location_info := LocationInfo file_0 682 26 682 36.
  Definition loc_190 : location_info := LocationInfo file_0 682 26 682 36.
  Definition loc_191 : location_info := LocationInfo file_0 682 26 682 33.
  Definition loc_192 : location_info := LocationInfo file_0 682 26 682 33.
  Definition loc_193 : location_info := LocationInfo file_0 682 27 682 28.
  Definition loc_194 : location_info := LocationInfo file_0 682 27 682 28.
  Definition loc_195 : location_info := LocationInfo file_0 682 34 682 35.
  Definition loc_196 : location_info := LocationInfo file_0 681 14 681 22.
  Definition loc_197 : location_info := LocationInfo file_0 681 15 681 16.
  Definition loc_198 : location_info := LocationInfo file_0 681 15 681 16.
  Definition loc_199 : location_info := LocationInfo file_0 681 25 681 53.
  Definition loc_200 : location_info := LocationInfo file_0 681 25 681 53.
  Definition loc_201 : location_info := LocationInfo file_0 681 25 681 53.
  Definition loc_202 : location_info := LocationInfo file_0 681 26 681 48.
  Definition loc_203 : location_info := LocationInfo file_0 681 36 681 47.
  Definition loc_204 : location_info := LocationInfo file_0 681 36 681 47.
  Definition loc_205 : location_info := LocationInfo file_0 681 38 681 39.
  Definition loc_206 : location_info := LocationInfo file_0 681 38 681 39.
  Definition loc_207 : location_info := LocationInfo file_0 681 50 681 51.
  Definition loc_208 : location_info := LocationInfo file_0 680 14 680 24.
  Definition loc_209 : location_info := LocationInfo file_0 680 14 680 24.
  Definition loc_210 : location_info := LocationInfo file_0 680 14 680 21.
  Definition loc_211 : location_info := LocationInfo file_0 680 14 680 21.
  Definition loc_212 : location_info := LocationInfo file_0 680 15 680 16.
  Definition loc_213 : location_info := LocationInfo file_0 680 15 680 16.
  Definition loc_214 : location_info := LocationInfo file_0 680 22 680 23.
  Definition loc_215 : location_info := LocationInfo file_0 680 27 680 35.
  Definition loc_216 : location_info := LocationInfo file_0 680 27 680 35.
  Definition loc_217 : location_info := LocationInfo file_0 680 28 680 29.
  Definition loc_218 : location_info := LocationInfo file_0 680 28 680 29.
  Definition loc_219 : location_info := LocationInfo file_0 679 14 679 24.
  Definition loc_220 : location_info := LocationInfo file_0 679 14 679 24.
  Definition loc_221 : location_info := LocationInfo file_0 679 14 679 21.
  Definition loc_222 : location_info := LocationInfo file_0 679 14 679 21.
  Definition loc_223 : location_info := LocationInfo file_0 679 15 679 16.
  Definition loc_224 : location_info := LocationInfo file_0 679 15 679 16.
  Definition loc_225 : location_info := LocationInfo file_0 679 22 679 23.
  Definition loc_226 : location_info := LocationInfo file_0 679 27 679 53.
  Definition loc_227 : location_info := LocationInfo file_0 679 28 679 48.
  Definition loc_228 : location_info := LocationInfo file_0 679 35 679 48.
  Definition loc_229 : location_info := LocationInfo file_0 679 36 679 43.
  Definition loc_230 : location_info := LocationInfo file_0 679 36 679 43.
  Definition loc_231 : location_info := LocationInfo file_0 679 37 679 38.
  Definition loc_232 : location_info := LocationInfo file_0 679 37 679 38.
  Definition loc_233 : location_info := LocationInfo file_0 679 46 679 47.
  Definition loc_234 : location_info := LocationInfo file_0 679 51 679 52.
  Definition loc_235 : location_info := LocationInfo file_0 677 14 677 21.
  Definition loc_236 : location_info := LocationInfo file_0 677 15 677 16.
  Definition loc_237 : location_info := LocationInfo file_0 677 15 677 16.
  Definition loc_238 : location_info := LocationInfo file_0 677 24 677 35.
  Definition loc_239 : location_info := LocationInfo file_0 677 24 677 31.
  Definition loc_240 : location_info := LocationInfo file_0 677 24 677 31.
  Definition loc_241 : location_info := LocationInfo file_0 677 25 677 26.
  Definition loc_242 : location_info := LocationInfo file_0 677 25 677 26.
  Definition loc_243 : location_info := LocationInfo file_0 677 34 677 35.
  Definition loc_246 : location_info := LocationInfo file_0 641 12 641 27.
  Definition loc_247 : location_info := LocationInfo file_0 642 12 642 83.
  Definition loc_248 : location_info := LocationInfo file_0 645 12 645 43.
  Definition loc_249 : location_info := LocationInfo file_0 647 12 647 34.
  Definition loc_250 : location_info := LocationInfo file_0 648 12 648 33.
  Definition loc_251 : location_info := LocationInfo file_0 648 33 649 30.
  Definition loc_252 : location_info := LocationInfo file_0 650 12 650 36.
  Definition loc_253 : location_info := LocationInfo file_0 652 12 652 59.
  Definition loc_254 : location_info := LocationInfo file_0 654 12 654 32.
  Definition loc_255 : location_info := LocationInfo file_0 654 12 654 28.
  Definition loc_256 : location_info := LocationInfo file_0 654 12 654 28.
  Definition loc_257 : location_info := LocationInfo file_0 654 29 654 30.
  Definition loc_258 : location_info := LocationInfo file_0 654 29 654 30.
  Definition loc_259 : location_info := LocationInfo file_0 652 12 652 19.
  Definition loc_260 : location_info := LocationInfo file_0 652 13 652 14.
  Definition loc_261 : location_info := LocationInfo file_0 652 13 652 14.
  Definition loc_262 : location_info := LocationInfo file_0 652 22 652 58.
  Definition loc_263 : location_info := LocationInfo file_0 652 31 652 58.
  Definition loc_264 : location_info := LocationInfo file_0 652 31 652 58.
  Definition loc_265 : location_info := LocationInfo file_0 652 31 652 58.
  Definition loc_266 : location_info := LocationInfo file_0 652 32 652 53.
  Definition loc_267 : location_info := LocationInfo file_0 652 42 652 52.
  Definition loc_268 : location_info := LocationInfo file_0 652 42 652 52.
  Definition loc_269 : location_info := LocationInfo file_0 652 44 652 45.
  Definition loc_270 : location_info := LocationInfo file_0 652 44 652 45.
  Definition loc_271 : location_info := LocationInfo file_0 652 55 652 56.
  Definition loc_272 : location_info := LocationInfo file_0 650 12 650 27.
  Definition loc_273 : location_info := LocationInfo file_0 650 13 650 14.
  Definition loc_274 : location_info := LocationInfo file_0 650 13 650 14.
  Definition loc_275 : location_info := LocationInfo file_0 650 30 650 35.
  Definition loc_276 : location_info := LocationInfo file_0 650 30 650 35.
  Definition loc_277 : location_info := LocationInfo file_0 648 12 648 20.
  Definition loc_278 : location_info := LocationInfo file_0 648 13 648 20.
  Definition loc_279 : location_info := LocationInfo file_0 648 13 648 20.
  Definition loc_280 : location_info := LocationInfo file_0 648 14 648 15.
  Definition loc_281 : location_info := LocationInfo file_0 648 14 648 15.
  Definition loc_282 : location_info := LocationInfo file_0 648 23 648 32.
  Definition loc_283 : location_info := LocationInfo file_0 648 23 648 32.
  Definition loc_284 : location_info := LocationInfo file_0 648 24 648 25.
  Definition loc_285 : location_info := LocationInfo file_0 648 24 648 25.
  Definition loc_286 : location_info := LocationInfo file_0 647 12 647 19.
  Definition loc_287 : location_info := LocationInfo file_0 647 13 647 14.
  Definition loc_288 : location_info := LocationInfo file_0 647 13 647 14.
  Definition loc_289 : location_info := LocationInfo file_0 647 22 647 33.
  Definition loc_290 : location_info := LocationInfo file_0 647 22 647 29.
  Definition loc_291 : location_info := LocationInfo file_0 647 22 647 29.
  Definition loc_292 : location_info := LocationInfo file_0 647 23 647 24.
  Definition loc_293 : location_info := LocationInfo file_0 647 23 647 24.
  Definition loc_294 : location_info := LocationInfo file_0 647 32 647 33.
  Definition loc_295 : location_info := LocationInfo file_0 645 12 645 32.
  Definition loc_296 : location_info := LocationInfo file_0 645 12 645 32.
  Definition loc_297 : location_info := LocationInfo file_0 645 33 645 34.
  Definition loc_298 : location_info := LocationInfo file_0 645 33 645 34.
  Definition loc_299 : location_info := LocationInfo file_0 645 36 645 41.
  Definition loc_300 : location_info := LocationInfo file_0 645 36 645 41.
  Definition loc_301 : location_info := LocationInfo file_0 642 12 642 17.
  Definition loc_302 : location_info := LocationInfo file_0 642 20 642 82.
  Definition loc_303 : location_info := LocationInfo file_0 642 20 642 78.
  Definition loc_304 : location_info := LocationInfo file_0 642 33 642 76.
  Definition loc_305 : location_info := LocationInfo file_0 642 34 642 69.
  Definition loc_306 : location_info := LocationInfo file_0 642 34 642 69.
  Definition loc_307 : location_info := LocationInfo file_0 642 34 642 69.
  Definition loc_308 : location_info := LocationInfo file_0 642 36 642 62.
  Definition loc_309 : location_info := LocationInfo file_0 642 50 642 61.
  Definition loc_310 : location_info := LocationInfo file_0 642 50 642 61.
  Definition loc_311 : location_info := LocationInfo file_0 642 52 642 53.
  Definition loc_312 : location_info := LocationInfo file_0 642 52 642 53.
  Definition loc_313 : location_info := LocationInfo file_0 642 64 642 66.
  Definition loc_314 : location_info := LocationInfo file_0 642 65 642 66.
  Definition loc_315 : location_info := LocationInfo file_0 642 73 642 75.
  Definition loc_316 : location_info := LocationInfo file_0 642 81 642 82.
  Definition loc_319 : location_info := LocationInfo file_0 688 14 688 29.
  Definition loc_320 : location_info := LocationInfo file_0 689 14 689 85.
  Definition loc_321 : location_info := LocationInfo file_0 692 14 692 45.
  Definition loc_322 : location_info := LocationInfo file_0 694 14 694 36.
  Definition loc_323 : location_info := LocationInfo file_0 695 14 695 35.
  Definition loc_324 : location_info := LocationInfo file_0 696 14 696 38.
  Definition loc_325 : location_info := LocationInfo file_0 698 14 698 61.
  Definition loc_326 : location_info := LocationInfo file_0 700 14 700 34.
  Definition loc_327 : location_info := LocationInfo file_0 700 14 700 30.
  Definition loc_328 : location_info := LocationInfo file_0 700 14 700 30.
  Definition loc_329 : location_info := LocationInfo file_0 700 31 700 32.
  Definition loc_330 : location_info := LocationInfo file_0 700 31 700 32.
  Definition loc_331 : location_info := LocationInfo file_0 698 14 698 21.
  Definition loc_332 : location_info := LocationInfo file_0 698 15 698 16.
  Definition loc_333 : location_info := LocationInfo file_0 698 15 698 16.
  Definition loc_334 : location_info := LocationInfo file_0 698 24 698 60.
  Definition loc_335 : location_info := LocationInfo file_0 698 33 698 60.
  Definition loc_336 : location_info := LocationInfo file_0 698 33 698 60.
  Definition loc_337 : location_info := LocationInfo file_0 698 33 698 60.
  Definition loc_338 : location_info := LocationInfo file_0 698 34 698 55.
  Definition loc_339 : location_info := LocationInfo file_0 698 44 698 54.
  Definition loc_340 : location_info := LocationInfo file_0 698 44 698 54.
  Definition loc_341 : location_info := LocationInfo file_0 698 46 698 47.
  Definition loc_342 : location_info := LocationInfo file_0 698 46 698 47.
  Definition loc_343 : location_info := LocationInfo file_0 698 57 698 58.
  Definition loc_344 : location_info := LocationInfo file_0 696 14 696 29.
  Definition loc_345 : location_info := LocationInfo file_0 696 15 696 16.
  Definition loc_346 : location_info := LocationInfo file_0 696 15 696 16.
  Definition loc_347 : location_info := LocationInfo file_0 696 32 696 37.
  Definition loc_348 : location_info := LocationInfo file_0 696 32 696 37.
  Definition loc_349 : location_info := LocationInfo file_0 695 14 695 22.
  Definition loc_350 : location_info := LocationInfo file_0 695 15 695 22.
  Definition loc_351 : location_info := LocationInfo file_0 695 15 695 22.
  Definition loc_352 : location_info := LocationInfo file_0 695 16 695 17.
  Definition loc_353 : location_info := LocationInfo file_0 695 16 695 17.
  Definition loc_354 : location_info := LocationInfo file_0 695 25 695 34.
  Definition loc_355 : location_info := LocationInfo file_0 695 25 695 34.
  Definition loc_356 : location_info := LocationInfo file_0 695 26 695 27.
  Definition loc_357 : location_info := LocationInfo file_0 695 26 695 27.
  Definition loc_358 : location_info := LocationInfo file_0 694 14 694 21.
  Definition loc_359 : location_info := LocationInfo file_0 694 15 694 16.
  Definition loc_360 : location_info := LocationInfo file_0 694 15 694 16.
  Definition loc_361 : location_info := LocationInfo file_0 694 24 694 35.
  Definition loc_362 : location_info := LocationInfo file_0 694 24 694 31.
  Definition loc_363 : location_info := LocationInfo file_0 694 24 694 31.
  Definition loc_364 : location_info := LocationInfo file_0 694 25 694 26.
  Definition loc_365 : location_info := LocationInfo file_0 694 25 694 26.
  Definition loc_366 : location_info := LocationInfo file_0 694 34 694 35.
  Definition loc_367 : location_info := LocationInfo file_0 692 14 692 34.
  Definition loc_368 : location_info := LocationInfo file_0 692 14 692 34.
  Definition loc_369 : location_info := LocationInfo file_0 692 35 692 36.
  Definition loc_370 : location_info := LocationInfo file_0 692 35 692 36.
  Definition loc_371 : location_info := LocationInfo file_0 692 38 692 43.
  Definition loc_372 : location_info := LocationInfo file_0 692 38 692 43.
  Definition loc_373 : location_info := LocationInfo file_0 689 14 689 19.
  Definition loc_374 : location_info := LocationInfo file_0 689 22 689 84.
  Definition loc_375 : location_info := LocationInfo file_0 689 22 689 80.
  Definition loc_376 : location_info := LocationInfo file_0 689 35 689 78.
  Definition loc_377 : location_info := LocationInfo file_0 689 36 689 71.
  Definition loc_378 : location_info := LocationInfo file_0 689 36 689 71.
  Definition loc_379 : location_info := LocationInfo file_0 689 36 689 71.
  Definition loc_380 : location_info := LocationInfo file_0 689 38 689 64.
  Definition loc_381 : location_info := LocationInfo file_0 689 52 689 63.
  Definition loc_382 : location_info := LocationInfo file_0 689 52 689 63.
  Definition loc_383 : location_info := LocationInfo file_0 689 54 689 55.
  Definition loc_384 : location_info := LocationInfo file_0 689 54 689 55.
  Definition loc_385 : location_info := LocationInfo file_0 689 66 689 68.
  Definition loc_386 : location_info := LocationInfo file_0 689 67 689 68.
  Definition loc_387 : location_info := LocationInfo file_0 689 75 689 77.
  Definition loc_388 : location_info := LocationInfo file_0 689 83 689 84.
  Definition loc_391 : location_info := LocationInfo file_0 658 12 658 30.
  Definition loc_392 : location_info := LocationInfo file_0 658 30 659 37.
  Definition loc_393 : location_info := LocationInfo file_0 661 12 661 42.
  Definition loc_394 : location_info := LocationInfo file_0 663 12 663 42.
  Definition loc_395 : location_info := LocationInfo file_0 663 12 663 38.
  Definition loc_396 : location_info := LocationInfo file_0 663 12 663 38.
  Definition loc_397 : location_info := LocationInfo file_0 663 39 663 40.
  Definition loc_398 : location_info := LocationInfo file_0 663 39 663 40.
  Definition loc_399 : location_info := LocationInfo file_0 661 12 661 38.
  Definition loc_400 : location_info := LocationInfo file_0 661 12 661 38.
  Definition loc_401 : location_info := LocationInfo file_0 661 39 661 40.
  Definition loc_402 : location_info := LocationInfo file_0 661 39 661 40.
  Definition loc_405 : location_info := LocationInfo file_0 666 57 667 42.
  Definition loc_406 : location_info := LocationInfo file_0 668 12 668 53.
  Definition loc_407 : location_info := LocationInfo file_0 669 12 669 22.
  Definition loc_408 : location_info := LocationInfo file_0 670 12 670 41.
  Definition loc_409 : location_info := LocationInfo file_0 671 12 671 22.
  Definition loc_410 : location_info := LocationInfo file_0 671 12 671 19.
  Definition loc_411 : location_info := LocationInfo file_0 671 13 671 14.
  Definition loc_412 : location_info := LocationInfo file_0 671 13 671 14.
  Definition loc_413 : location_info := LocationInfo file_0 670 12 670 19.
  Definition loc_414 : location_info := LocationInfo file_0 670 13 670 14.
  Definition loc_415 : location_info := LocationInfo file_0 670 13 670 14.
  Definition loc_416 : location_info := LocationInfo file_0 670 22 670 40.
  Definition loc_417 : location_info := LocationInfo file_0 670 22 670 29.
  Definition loc_418 : location_info := LocationInfo file_0 670 22 670 29.
  Definition loc_419 : location_info := LocationInfo file_0 670 23 670 24.
  Definition loc_420 : location_info := LocationInfo file_0 670 23 670 24.
  Definition loc_421 : location_info := LocationInfo file_0 670 32 670 40.
  Definition loc_422 : location_info := LocationInfo file_0 670 32 670 40.
  Definition loc_423 : location_info := LocationInfo file_0 670 33 670 40.
  Definition loc_424 : location_info := LocationInfo file_0 670 33 670 40.
  Definition loc_425 : location_info := LocationInfo file_0 670 34 670 35.
  Definition loc_426 : location_info := LocationInfo file_0 670 34 670 35.
  Definition loc_427 : location_info := LocationInfo file_0 669 12 669 19.
  Definition loc_428 : location_info := LocationInfo file_0 669 13 669 14.
  Definition loc_429 : location_info := LocationInfo file_0 669 13 669 14.
  Definition loc_430 : location_info := LocationInfo file_0 668 12 668 21.
  Definition loc_431 : location_info := LocationInfo file_0 668 13 668 14.
  Definition loc_432 : location_info := LocationInfo file_0 668 13 668 14.
  Definition loc_433 : location_info := LocationInfo file_0 668 24 668 52.
  Definition loc_434 : location_info := LocationInfo file_0 668 24 668 52.
  Definition loc_435 : location_info := LocationInfo file_0 668 24 668 52.
  Definition loc_436 : location_info := LocationInfo file_0 668 25 668 47.
  Definition loc_437 : location_info := LocationInfo file_0 668 35 668 46.
  Definition loc_438 : location_info := LocationInfo file_0 668 35 668 46.
  Definition loc_439 : location_info := LocationInfo file_0 668 37 668 38.
  Definition loc_440 : location_info := LocationInfo file_0 668 37 668 38.
  Definition loc_441 : location_info := LocationInfo file_0 668 49 668 50.
  Definition loc_444 : location_info := LocationInfo file_0 704 14 704 32.
  Definition loc_445 : location_info := LocationInfo file_0 706 14 706 33.
  Definition loc_446 : location_info := LocationInfo file_0 708 14 708 33.
  Definition loc_447 : location_info := LocationInfo file_0 708 14 708 29.
  Definition loc_448 : location_info := LocationInfo file_0 708 14 708 29.
  Definition loc_449 : location_info := LocationInfo file_0 708 30 708 31.
  Definition loc_450 : location_info := LocationInfo file_0 708 30 708 31.
  Definition loc_451 : location_info := LocationInfo file_0 706 14 706 29.
  Definition loc_452 : location_info := LocationInfo file_0 706 14 706 29.
  Definition loc_453 : location_info := LocationInfo file_0 706 30 706 31.
  Definition loc_454 : location_info := LocationInfo file_0 706 30 706 31.
  Definition loc_457 : location_info := LocationInfo file_0 712 14 712 55.
  Definition loc_458 : location_info := LocationInfo file_0 714 14 714 24.
  Definition loc_459 : location_info := LocationInfo file_0 716 14 716 36.
  Definition loc_460 : location_info := LocationInfo file_0 716 14 716 21.
  Definition loc_461 : location_info := LocationInfo file_0 716 15 716 16.
  Definition loc_462 : location_info := LocationInfo file_0 716 15 716 16.
  Definition loc_463 : location_info := LocationInfo file_0 716 24 716 35.
  Definition loc_464 : location_info := LocationInfo file_0 716 24 716 31.
  Definition loc_465 : location_info := LocationInfo file_0 716 24 716 31.
  Definition loc_466 : location_info := LocationInfo file_0 716 25 716 26.
  Definition loc_467 : location_info := LocationInfo file_0 716 25 716 26.
  Definition loc_468 : location_info := LocationInfo file_0 716 34 716 35.
  Definition loc_469 : location_info := LocationInfo file_0 714 14 714 21.
  Definition loc_470 : location_info := LocationInfo file_0 714 15 714 16.
  Definition loc_471 : location_info := LocationInfo file_0 714 15 714 16.
  Definition loc_472 : location_info := LocationInfo file_0 712 14 712 23.
  Definition loc_473 : location_info := LocationInfo file_0 712 15 712 16.
  Definition loc_474 : location_info := LocationInfo file_0 712 15 712 16.
  Definition loc_475 : location_info := LocationInfo file_0 712 26 712 54.
  Definition loc_476 : location_info := LocationInfo file_0 712 26 712 54.
  Definition loc_477 : location_info := LocationInfo file_0 712 26 712 54.
  Definition loc_478 : location_info := LocationInfo file_0 712 27 712 49.
  Definition loc_479 : location_info := LocationInfo file_0 712 37 712 48.
  Definition loc_480 : location_info := LocationInfo file_0 712 37 712 48.
  Definition loc_481 : location_info := LocationInfo file_0 712 39 712 40.
  Definition loc_482 : location_info := LocationInfo file_0 712 39 712 40.
  Definition loc_483 : location_info := LocationInfo file_0 712 51 712 52.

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

  (* Definition of function [rocq_cofix_push_args]. *)
  Definition impl_rocq_cofix_push_args (global_rocq_ensure_stack : loc): function := {|
    f_args := [
      ("s", void*);
      ("nargs", it_layout u64)
    ];
    f_local_vars := [
      ("i", it_layout u64)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_12 ;
        expr: (LocInfoE loc_12 (Call (LocInfoE loc_60 (global_rocq_ensure_stack)) [@{expr} LocInfoE loc_61 (use{PtrOp} (LocInfoE loc_62 ("s"))) ;
        LocInfoE loc_63 (UnOp (CastOp $ IntOp i32) (IntOp u64) (LocInfoE loc_63 ((LocInfoE loc_64 (use{IntOp u64} (LocInfoE loc_65 ("nargs")))) +{IntOp u64, IntOp u64} (LocInfoE loc_66 (UnOp (CastOp $ IntOp u64) (IntOp i32) (LocInfoE loc_66 (i2v 1 i32))))))) ])) ;
        locinfo: loc_13 ;
        LocInfoE loc_49 ((LocInfoE loc_50 (!{PtrOp} (LocInfoE loc_51 ("s")))) at{struct_vm_state} "sp") <-{ PtrOp }
          LocInfoE loc_52 ((LocInfoE loc_53 (use{PtrOp} (LocInfoE loc_54 ((LocInfoE loc_55 (!{PtrOp} (LocInfoE loc_56 ("s")))) at{struct_vm_state} "sp")))) at_neg_offset{it_layout i64, PtrOp, IntOp u64} (LocInfoE loc_57 (use{IntOp u64} (LocInfoE loc_58 ("nargs"))))) ;
        locinfo: loc_15 ;
        LocInfoE loc_47 ("i") <-{ IntOp u64 }
          LocInfoE loc_48 (UnOp (CastOp $ IntOp u64) (IntOp i32) (LocInfoE loc_48 (i2v 0 i32))) ;
        locinfo: loc_16 ;
        Goto "#1"
      ]> $
      <[ "#1" :=
        locinfo: loc_42 ;
        if{IntOp i32, None}: LocInfoE loc_42 ((LocInfoE loc_43 (use{IntOp u64} (LocInfoE loc_44 ("i")))) <{IntOp u64, IntOp u64, i32} (LocInfoE loc_45 (use{IntOp u64} (LocInfoE loc_46 ("nargs")))))
        then
        locinfo: loc_18 ;
          Goto "#2"
        else
        Goto "#3"
      ]> $
      <[ "#2" :=
        locinfo: loc_18 ;
        LocInfoE loc_23 ((LocInfoE loc_24 (!{PtrOp} (LocInfoE loc_25 ((LocInfoE loc_26 (!{PtrOp} (LocInfoE loc_27 ("s")))) at{struct_vm_state} "sp")))) at_offset{it_layout i64, PtrOp, IntOp u64} (LocInfoE loc_28 (use{IntOp u64} (LocInfoE loc_29 ("i"))))) <-{ IntOp i64 }
          LocInfoE loc_30 (use{IntOp i64} (LocInfoE loc_32 ((LocInfoE loc_33 (UnOp (CastOp $ PtrOp) (IntOp i64) (LocInfoE loc_34 (use{IntOp i64} (LocInfoE loc_35 ((LocInfoE loc_36 (!{PtrOp} (LocInfoE loc_37 ("s")))) at{struct_vm_state} "accu")))))) at_offset{it_layout i64, PtrOp, IntOp u64} (LocInfoE loc_38 ((LocInfoE loc_39 (use{IntOp u64} (LocInfoE loc_40 ("i")))) +{IntOp u64, IntOp u64} (LocInfoE loc_41 (UnOp (CastOp $ IntOp u64) (IntOp i32) (LocInfoE loc_41 (i2v 3 i32))))))))) ;
        locinfo: loc_19 ;
        Goto "__cerb_continue0"
      ]> $
      <[ "#3" :=
        Return (VOID)
      ]> $
      <[ "__cerb_continue0" :=
        locinfo: loc_20 ;
        LocInfoE loc_21 ("i") <-{ IntOp u64 }
          LocInfoE loc_20 ((LocInfoE loc_20 (use{IntOp u64} (LocInfoE loc_21 ("i")))) +{IntOp u64, IntOp u64} (LocInfoE loc_20 (i2v 1 u64))) ;
        locinfo: loc_16 ;
        Goto "#1"
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_makeswitchblock_frame]. *)
  Definition impl_rocq_makeswitchblock_frame : function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_69 ;
        LocInfoE loc_151 ((LocInfoE loc_152 (!{PtrOp} (LocInfoE loc_153 ("s")))) at{struct_vm_state} "sp") <-{ PtrOp }
          LocInfoE loc_154 ((LocInfoE loc_155 (use{PtrOp} (LocInfoE loc_156 ((LocInfoE loc_157 (!{PtrOp} (LocInfoE loc_158 ("s")))) at{struct_vm_state} "sp")))) at_neg_offset{it_layout i64, PtrOp, IntOp i32} (LocInfoE loc_159 (i2v 2 i32))) ;
        locinfo: loc_70 ;
        LocInfoE loc_148 ((LocInfoE loc_149 (!{PtrOp} (LocInfoE loc_150 ("s")))) at{struct_vm_state} "pc") <-{ PtrOp }
          LocInfoE loc_70 ((LocInfoE loc_70 (use{PtrOp} (LocInfoE loc_148 ((LocInfoE loc_149 (!{PtrOp} (LocInfoE loc_150 ("s")))) at{struct_vm_state} "pc")))) at_offset{it_layout i32, PtrOp, IntOp i32} (LocInfoE loc_70 (i2v 1 i32))) ;
        locinfo: loc_71 ;
        LocInfoE loc_128 ((LocInfoE loc_129 (!{PtrOp} (LocInfoE loc_130 ((LocInfoE loc_131 (!{PtrOp} (LocInfoE loc_132 ("s")))) at{struct_vm_state} "sp")))) at_offset{it_layout i64, PtrOp, IntOp i32} (LocInfoE loc_133 (i2v 0 i32))) <-{ IntOp i64 }
          LocInfoE loc_134 ((LocInfoE loc_135 (UnOp (CastOp $ IntOp i64) (PtrOp) (LocInfoE loc_136 ((LocInfoE loc_137 (use{PtrOp} (LocInfoE loc_138 ((LocInfoE loc_139 (!{PtrOp} (LocInfoE loc_140 ("s")))) at{struct_vm_state} "pc")))) at_offset{it_layout i32, PtrOp, IntOp i32} (LocInfoE loc_141 (use{IntOp i32} (LocInfoE loc_143 (!{PtrOp} (LocInfoE loc_144 ((LocInfoE loc_145 (!{PtrOp} (LocInfoE loc_146 ("s")))) at{struct_vm_state} "pc")))))))))) +{IntOp i64, IntOp i64} (LocInfoE loc_147 (UnOp (CastOp $ IntOp i64) (IntOp i32) (LocInfoE loc_147 (i2v 1 i32))))) ;
        locinfo: loc_72 ;
        LocInfoE loc_117 ((LocInfoE loc_118 (!{PtrOp} (LocInfoE loc_119 ((LocInfoE loc_120 (!{PtrOp} (LocInfoE loc_121 ("s")))) at{struct_vm_state} "sp")))) at_offset{it_layout i64, PtrOp, IntOp i32} (LocInfoE loc_122 (i2v 1 i32))) <-{ IntOp i64 }
          LocInfoE loc_123 (use{IntOp i64} (LocInfoE loc_124 ((LocInfoE loc_125 (!{PtrOp} (LocInfoE loc_126 ("s")))) at{struct_vm_state} "env"))) ;
        locinfo: loc_73 ;
        LocInfoE loc_104 ((LocInfoE loc_105 (!{PtrOp} (LocInfoE loc_106 ("s")))) at{struct_vm_state} "env") <-{ IntOp i64 }
          LocInfoE loc_107 (use{IntOp i64} (LocInfoE loc_109 ((LocInfoE loc_110 (UnOp (CastOp $ PtrOp) (IntOp i64) (LocInfoE loc_111 (use{IntOp i64} (LocInfoE loc_112 ((LocInfoE loc_113 (!{PtrOp} (LocInfoE loc_114 ("s")))) at{struct_vm_state} "accu")))))) at_offset{it_layout i64, PtrOp, IntOp i32} (LocInfoE loc_115 (i2v 0 i32))))) ;
        locinfo: loc_74 ;
        LocInfoE loc_93 ((LocInfoE loc_94 (!{PtrOp} (LocInfoE loc_95 ("s")))) at{struct_vm_state} "accu") <-{ IntOp i64 }
          LocInfoE loc_96 (use{IntOp i64} (LocInfoE loc_98 ((LocInfoE loc_99 (!{PtrOp} (LocInfoE loc_100 ((LocInfoE loc_101 (!{PtrOp} (LocInfoE loc_102 ("s")))) at{struct_vm_state} "sp")))) at_offset{it_layout i64, PtrOp, IntOp i32} (LocInfoE loc_103 (i2v 2 i32))))) ;
        locinfo: loc_75 ;
        LocInfoE loc_77 ((LocInfoE loc_78 (!{PtrOp} (LocInfoE loc_79 ((LocInfoE loc_80 (!{PtrOp} (LocInfoE loc_81 ("s")))) at{struct_vm_state} "sp")))) at_offset{it_layout i64, PtrOp, IntOp i32} (LocInfoE loc_82 (i2v 2 i32))) <-{ IntOp i64 }
          LocInfoE loc_83 ((LocInfoE loc_84 (UnOp (CastOp $ IntOp i64) (IntOp u64) (LocInfoE loc_85 ((LocInfoE loc_86 (UnOp (CastOp $ IntOp u64) (IntOp i64) (LocInfoE loc_87 (use{IntOp i64} (LocInfoE loc_88 ((LocInfoE loc_89 (!{PtrOp} (LocInfoE loc_90 ("s")))) at{struct_vm_state} "extra_args")))))) <<{IntOp u64, IntOp u64} (LocInfoE loc_91 (UnOp (CastOp $ IntOp u64) (IntOp i32) (LocInfoE loc_91 (i2v 1 i32)))))))) +{IntOp i64, IntOp i64} (LocInfoE loc_92 (UnOp (CastOp $ IntOp i64) (IntOp i32) (LocInfoE loc_92 (i2v 1 i32))))) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_proj_frame]. *)
  Definition impl_rocq_proj_frame : function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_162 ;
        LocInfoE loc_235 ((LocInfoE loc_236 (!{PtrOp} (LocInfoE loc_237 ("s")))) at{struct_vm_state} "sp") <-{ PtrOp }
          LocInfoE loc_238 ((LocInfoE loc_239 (use{PtrOp} (LocInfoE loc_240 ((LocInfoE loc_241 (!{PtrOp} (LocInfoE loc_242 ("s")))) at{struct_vm_state} "sp")))) at_neg_offset{it_layout i64, PtrOp, IntOp i32} (LocInfoE loc_243 (i2v 2 i32))) ;
        locinfo: loc_163 ;
        LocInfoE loc_220 ((LocInfoE loc_221 (!{PtrOp} (LocInfoE loc_222 ((LocInfoE loc_223 (!{PtrOp} (LocInfoE loc_224 ("s")))) at{struct_vm_state} "sp")))) at_offset{it_layout i64, PtrOp, IntOp i32} (LocInfoE loc_225 (i2v 0 i32))) <-{ IntOp i64 }
          LocInfoE loc_226 ((LocInfoE loc_227 (UnOp (CastOp $ IntOp i64) (PtrOp) (LocInfoE loc_228 ((LocInfoE loc_229 (use{PtrOp} (LocInfoE loc_230 ((LocInfoE loc_231 (!{PtrOp} (LocInfoE loc_232 ("s")))) at{struct_vm_state} "pc")))) at_neg_offset{it_layout i32, PtrOp, IntOp i32} (LocInfoE loc_233 (i2v 1 i32)))))) +{IntOp i64, IntOp i64} (LocInfoE loc_234 (UnOp (CastOp $ IntOp i64) (IntOp i32) (LocInfoE loc_234 (i2v 1 i32))))) ;
        locinfo: loc_164 ;
        LocInfoE loc_209 ((LocInfoE loc_210 (!{PtrOp} (LocInfoE loc_211 ((LocInfoE loc_212 (!{PtrOp} (LocInfoE loc_213 ("s")))) at{struct_vm_state} "sp")))) at_offset{it_layout i64, PtrOp, IntOp i32} (LocInfoE loc_214 (i2v 1 i32))) <-{ IntOp i64 }
          LocInfoE loc_215 (use{IntOp i64} (LocInfoE loc_216 ((LocInfoE loc_217 (!{PtrOp} (LocInfoE loc_218 ("s")))) at{struct_vm_state} "env"))) ;
        locinfo: loc_165 ;
        LocInfoE loc_196 ((LocInfoE loc_197 (!{PtrOp} (LocInfoE loc_198 ("s")))) at{struct_vm_state} "env") <-{ IntOp i64 }
          LocInfoE loc_199 (use{IntOp i64} (LocInfoE loc_201 ((LocInfoE loc_202 (UnOp (CastOp $ PtrOp) (IntOp i64) (LocInfoE loc_203 (use{IntOp i64} (LocInfoE loc_204 ((LocInfoE loc_205 (!{PtrOp} (LocInfoE loc_206 ("s")))) at{struct_vm_state} "accu")))))) at_offset{it_layout i64, PtrOp, IntOp i32} (LocInfoE loc_207 (i2v 0 i32))))) ;
        locinfo: loc_166 ;
        LocInfoE loc_185 ((LocInfoE loc_186 (!{PtrOp} (LocInfoE loc_187 ("s")))) at{struct_vm_state} "accu") <-{ IntOp i64 }
          LocInfoE loc_188 (use{IntOp i64} (LocInfoE loc_190 ((LocInfoE loc_191 (!{PtrOp} (LocInfoE loc_192 ((LocInfoE loc_193 (!{PtrOp} (LocInfoE loc_194 ("s")))) at{struct_vm_state} "sp")))) at_offset{it_layout i64, PtrOp, IntOp i32} (LocInfoE loc_195 (i2v 2 i32))))) ;
        locinfo: loc_167 ;
        LocInfoE loc_169 ((LocInfoE loc_170 (!{PtrOp} (LocInfoE loc_171 ((LocInfoE loc_172 (!{PtrOp} (LocInfoE loc_173 ("s")))) at{struct_vm_state} "sp")))) at_offset{it_layout i64, PtrOp, IntOp i32} (LocInfoE loc_174 (i2v 2 i32))) <-{ IntOp i64 }
          LocInfoE loc_175 ((LocInfoE loc_176 (UnOp (CastOp $ IntOp i64) (IntOp u64) (LocInfoE loc_177 ((LocInfoE loc_178 (UnOp (CastOp $ IntOp u64) (IntOp i64) (LocInfoE loc_179 (use{IntOp i64} (LocInfoE loc_180 ((LocInfoE loc_181 (!{PtrOp} (LocInfoE loc_182 ("s")))) at{struct_vm_state} "extra_args")))))) <<{IntOp u64, IntOp u64} (LocInfoE loc_183 (UnOp (CastOp $ IntOp u64) (IntOp i32) (LocInfoE loc_183 (i2v 1 i32)))))))) +{IntOp i64, IntOp i64} (LocInfoE loc_184 (UnOp (CastOp $ IntOp i64) (IntOp i32) (LocInfoE loc_184 (i2v 1 i32))))) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_makeswitchblock_enter]. *)
  Definition impl_rocq_makeswitchblock_enter (global_rocq_check_stack global_rocq_cofix_push_args : loc): function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
      ("nargs", it_layout u64)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_247 ;
        LocInfoE loc_301 ("nargs") <-{ IntOp u64 }
          LocInfoE loc_302 ((LocInfoE loc_303 (UnOp (CastOp $ IntOp u64) (IntOp u64) (LocInfoE loc_304 ((LocInfoE loc_305 (use{IntOp u64} (LocInfoE loc_307 ((LocInfoE loc_308 (UnOp (CastOp $ PtrOp) (IntOp i64) (LocInfoE loc_309 (use{IntOp i64} (LocInfoE loc_310 ((LocInfoE loc_311 (!{PtrOp} (LocInfoE loc_312 ("s")))) at{struct_vm_state} "accu")))))) at_offset{it_layout u64, PtrOp, IntOp i32} (LocInfoE loc_313 (UnOp NegOp (IntOp i32) (LocInfoE loc_314 (i2v 1 i32)))))))) >>{IntOp u64, IntOp u64} (LocInfoE loc_315 (UnOp (CastOp $ IntOp u64) (IntOp i32) (LocInfoE loc_315 (i2v 10 i32)))))))) -{IntOp u64, IntOp u64} (LocInfoE loc_316 (UnOp (CastOp $ IntOp u64) (IntOp i32) (LocInfoE loc_316 (i2v 3 i32))))) ;
        locinfo: loc_248 ;
        expr: (LocInfoE loc_248 (Call (LocInfoE loc_296 (global_rocq_cofix_push_args)) [@{expr} LocInfoE loc_297 (use{PtrOp} (LocInfoE loc_298 ("s"))) ;
        LocInfoE loc_299 (use{IntOp u64} (LocInfoE loc_300 ("nargs"))) ])) ;
        locinfo: loc_249 ;
        LocInfoE loc_286 ((LocInfoE loc_287 (!{PtrOp} (LocInfoE loc_288 ("s")))) at{struct_vm_state} "sp") <-{ PtrOp }
          LocInfoE loc_289 ((LocInfoE loc_290 (use{PtrOp} (LocInfoE loc_291 ((LocInfoE loc_292 (!{PtrOp} (LocInfoE loc_293 ("s")))) at{struct_vm_state} "sp")))) at_neg_offset{it_layout i64, PtrOp, IntOp i32} (LocInfoE loc_294 (i2v 1 i32))) ;
        locinfo: loc_250 ;
        LocInfoE loc_278 (!{PtrOp} (LocInfoE loc_279 ((LocInfoE loc_280 (!{PtrOp} (LocInfoE loc_281 ("s")))) at{struct_vm_state} "sp"))) <-{ IntOp i64 }
          LocInfoE loc_282 (use{IntOp i64} (LocInfoE loc_283 ((LocInfoE loc_284 (!{PtrOp} (LocInfoE loc_285 ("s")))) at{struct_vm_state} "accu"))) ;
        locinfo: loc_252 ;
        LocInfoE loc_272 ((LocInfoE loc_273 (!{PtrOp} (LocInfoE loc_274 ("s")))) at{struct_vm_state} "extra_args") <-{ IntOp i64 }
          LocInfoE loc_275 (UnOp (CastOp $ IntOp i64) (IntOp u64) (LocInfoE loc_275 (use{IntOp u64} (LocInfoE loc_276 ("nargs"))))) ;
        locinfo: loc_253 ;
        LocInfoE loc_259 ((LocInfoE loc_260 (!{PtrOp} (LocInfoE loc_261 ("s")))) at{struct_vm_state} "pc") <-{ PtrOp }
          LocInfoE loc_262 (UnOp (CastOp $ PtrOp) (IntOp i64) (LocInfoE loc_263 (use{IntOp i64} (LocInfoE loc_265 ((LocInfoE loc_266 (UnOp (CastOp $ PtrOp) (IntOp i64) (LocInfoE loc_267 (use{IntOp i64} (LocInfoE loc_268 ((LocInfoE loc_269 (!{PtrOp} (LocInfoE loc_270 ("s")))) at{struct_vm_state} "env")))))) at_offset{it_layout i64, PtrOp, IntOp i32} (LocInfoE loc_271 (i2v 0 i32))))))) ;
        locinfo: loc_254 ;
        expr: (LocInfoE loc_254 (Call (LocInfoE loc_256 (global_rocq_check_stack)) [@{expr} LocInfoE loc_257 (use{PtrOp} (LocInfoE loc_258 ("s"))) ])) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_proj_enter]. *)
  Definition impl_rocq_proj_enter (global_rocq_check_stack global_rocq_cofix_push_args : loc): function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
      ("nargs", it_layout u64)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_320 ;
        LocInfoE loc_373 ("nargs") <-{ IntOp u64 }
          LocInfoE loc_374 ((LocInfoE loc_375 (UnOp (CastOp $ IntOp u64) (IntOp u64) (LocInfoE loc_376 ((LocInfoE loc_377 (use{IntOp u64} (LocInfoE loc_379 ((LocInfoE loc_380 (UnOp (CastOp $ PtrOp) (IntOp i64) (LocInfoE loc_381 (use{IntOp i64} (LocInfoE loc_382 ((LocInfoE loc_383 (!{PtrOp} (LocInfoE loc_384 ("s")))) at{struct_vm_state} "accu")))))) at_offset{it_layout u64, PtrOp, IntOp i32} (LocInfoE loc_385 (UnOp NegOp (IntOp i32) (LocInfoE loc_386 (i2v 1 i32)))))))) >>{IntOp u64, IntOp u64} (LocInfoE loc_387 (UnOp (CastOp $ IntOp u64) (IntOp i32) (LocInfoE loc_387 (i2v 10 i32)))))))) -{IntOp u64, IntOp u64} (LocInfoE loc_388 (UnOp (CastOp $ IntOp u64) (IntOp i32) (LocInfoE loc_388 (i2v 3 i32))))) ;
        locinfo: loc_321 ;
        expr: (LocInfoE loc_321 (Call (LocInfoE loc_368 (global_rocq_cofix_push_args)) [@{expr} LocInfoE loc_369 (use{PtrOp} (LocInfoE loc_370 ("s"))) ;
        LocInfoE loc_371 (use{IntOp u64} (LocInfoE loc_372 ("nargs"))) ])) ;
        locinfo: loc_322 ;
        LocInfoE loc_358 ((LocInfoE loc_359 (!{PtrOp} (LocInfoE loc_360 ("s")))) at{struct_vm_state} "sp") <-{ PtrOp }
          LocInfoE loc_361 ((LocInfoE loc_362 (use{PtrOp} (LocInfoE loc_363 ((LocInfoE loc_364 (!{PtrOp} (LocInfoE loc_365 ("s")))) at{struct_vm_state} "sp")))) at_neg_offset{it_layout i64, PtrOp, IntOp i32} (LocInfoE loc_366 (i2v 1 i32))) ;
        locinfo: loc_323 ;
        LocInfoE loc_350 (!{PtrOp} (LocInfoE loc_351 ((LocInfoE loc_352 (!{PtrOp} (LocInfoE loc_353 ("s")))) at{struct_vm_state} "sp"))) <-{ IntOp i64 }
          LocInfoE loc_354 (use{IntOp i64} (LocInfoE loc_355 ((LocInfoE loc_356 (!{PtrOp} (LocInfoE loc_357 ("s")))) at{struct_vm_state} "accu"))) ;
        locinfo: loc_324 ;
        LocInfoE loc_344 ((LocInfoE loc_345 (!{PtrOp} (LocInfoE loc_346 ("s")))) at{struct_vm_state} "extra_args") <-{ IntOp i64 }
          LocInfoE loc_347 (UnOp (CastOp $ IntOp i64) (IntOp u64) (LocInfoE loc_347 (use{IntOp u64} (LocInfoE loc_348 ("nargs"))))) ;
        locinfo: loc_325 ;
        LocInfoE loc_331 ((LocInfoE loc_332 (!{PtrOp} (LocInfoE loc_333 ("s")))) at{struct_vm_state} "pc") <-{ PtrOp }
          LocInfoE loc_334 (UnOp (CastOp $ PtrOp) (IntOp i64) (LocInfoE loc_335 (use{IntOp i64} (LocInfoE loc_337 ((LocInfoE loc_338 (UnOp (CastOp $ PtrOp) (IntOp i64) (LocInfoE loc_339 (use{IntOp i64} (LocInfoE loc_340 ((LocInfoE loc_341 (!{PtrOp} (LocInfoE loc_342 ("s")))) at{struct_vm_state} "env")))))) at_offset{it_layout i64, PtrOp, IntOp i32} (LocInfoE loc_343 (i2v 0 i32))))))) ;
        locinfo: loc_326 ;
        expr: (LocInfoE loc_326 (Call (LocInfoE loc_328 (global_rocq_check_stack)) [@{expr} LocInfoE loc_329 (use{PtrOp} (LocInfoE loc_330 ("s"))) ])) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_makeswitchblock_force]. *)
  Definition impl_rocq_makeswitchblock_force (global_rocq_makeswitchblock_enter global_rocq_makeswitchblock_frame : loc): function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
      ("i", it_layout u64);
      ("nargs", it_layout u64)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_393 ;
        expr: (LocInfoE loc_393 (Call (LocInfoE loc_400 (global_rocq_makeswitchblock_frame)) [@{expr} LocInfoE loc_401 (use{PtrOp} (LocInfoE loc_402 ("s"))) ])) ;
        locinfo: loc_394 ;
        expr: (LocInfoE loc_394 (Call (LocInfoE loc_396 (global_rocq_makeswitchblock_enter)) [@{expr} LocInfoE loc_397 (use{PtrOp} (LocInfoE loc_398 ("s"))) ])) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_makeswitchblock_cofixeval]. *)
  Definition impl_rocq_makeswitchblock_cofixeval : function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_406 ;
        LocInfoE loc_430 ((LocInfoE loc_431 (!{PtrOp} (LocInfoE loc_432 ("s")))) at{struct_vm_state} "accu") <-{ IntOp i64 }
          LocInfoE loc_433 (use{IntOp i64} (LocInfoE loc_435 ((LocInfoE loc_436 (UnOp (CastOp $ PtrOp) (IntOp i64) (LocInfoE loc_437 (use{IntOp i64} (LocInfoE loc_438 ((LocInfoE loc_439 (!{PtrOp} (LocInfoE loc_440 ("s")))) at{struct_vm_state} "accu")))))) at_offset{it_layout i64, PtrOp, IntOp i32} (LocInfoE loc_441 (i2v 1 i32))))) ;
        locinfo: loc_407 ;
        LocInfoE loc_427 ((LocInfoE loc_428 (!{PtrOp} (LocInfoE loc_429 ("s")))) at{struct_vm_state} "pc") <-{ PtrOp }
          LocInfoE loc_407 ((LocInfoE loc_407 (use{PtrOp} (LocInfoE loc_427 ((LocInfoE loc_428 (!{PtrOp} (LocInfoE loc_429 ("s")))) at{struct_vm_state} "pc")))) at_offset{it_layout i32, PtrOp, IntOp i32} (LocInfoE loc_407 (i2v 1 i32))) ;
        locinfo: loc_408 ;
        LocInfoE loc_413 ((LocInfoE loc_414 (!{PtrOp} (LocInfoE loc_415 ("s")))) at{struct_vm_state} "pc") <-{ PtrOp }
          LocInfoE loc_416 ((LocInfoE loc_417 (use{PtrOp} (LocInfoE loc_418 ((LocInfoE loc_419 (!{PtrOp} (LocInfoE loc_420 ("s")))) at{struct_vm_state} "pc")))) at_offset{it_layout i32, PtrOp, IntOp i32} (LocInfoE loc_421 (use{IntOp i32} (LocInfoE loc_423 (!{PtrOp} (LocInfoE loc_424 ((LocInfoE loc_425 (!{PtrOp} (LocInfoE loc_426 ("s")))) at{struct_vm_state} "pc"))))))) ;
        locinfo: loc_409 ;
        LocInfoE loc_410 ((LocInfoE loc_411 (!{PtrOp} (LocInfoE loc_412 ("s")))) at{struct_vm_state} "sp") <-{ PtrOp }
          LocInfoE loc_409 ((LocInfoE loc_409 (use{PtrOp} (LocInfoE loc_410 ((LocInfoE loc_411 (!{PtrOp} (LocInfoE loc_412 ("s")))) at{struct_vm_state} "sp")))) at_offset{it_layout i64, PtrOp, IntOp i32} (LocInfoE loc_409 (i2v 1 i32))) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_proj_force]. *)
  Definition impl_rocq_proj_force (global_rocq_proj_enter global_rocq_proj_frame : loc): function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
      ("i", it_layout u64);
      ("nargs", it_layout u64)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_445 ;
        expr: (LocInfoE loc_445 (Call (LocInfoE loc_452 (global_rocq_proj_frame)) [@{expr} LocInfoE loc_453 (use{PtrOp} (LocInfoE loc_454 ("s"))) ])) ;
        locinfo: loc_446 ;
        expr: (LocInfoE loc_446 (Call (LocInfoE loc_448 (global_rocq_proj_enter)) [@{expr} LocInfoE loc_449 (use{PtrOp} (LocInfoE loc_450 ("s"))) ])) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_proj_cofixeval]. *)
  Definition impl_rocq_proj_cofixeval : function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_457 ;
        LocInfoE loc_472 ((LocInfoE loc_473 (!{PtrOp} (LocInfoE loc_474 ("s")))) at{struct_vm_state} "accu") <-{ IntOp i64 }
          LocInfoE loc_475 (use{IntOp i64} (LocInfoE loc_477 ((LocInfoE loc_478 (UnOp (CastOp $ PtrOp) (IntOp i64) (LocInfoE loc_479 (use{IntOp i64} (LocInfoE loc_480 ((LocInfoE loc_481 (!{PtrOp} (LocInfoE loc_482 ("s")))) at{struct_vm_state} "accu")))))) at_offset{it_layout i64, PtrOp, IntOp i32} (LocInfoE loc_483 (i2v 1 i32))))) ;
        locinfo: loc_458 ;
        LocInfoE loc_469 ((LocInfoE loc_470 (!{PtrOp} (LocInfoE loc_471 ("s")))) at{struct_vm_state} "sp") <-{ PtrOp }
          LocInfoE loc_458 ((LocInfoE loc_458 (use{PtrOp} (LocInfoE loc_469 ((LocInfoE loc_470 (!{PtrOp} (LocInfoE loc_471 ("s")))) at{struct_vm_state} "sp")))) at_offset{it_layout i64, PtrOp, IntOp i32} (LocInfoE loc_458 (i2v 1 i32))) ;
        locinfo: loc_459 ;
        LocInfoE loc_460 ((LocInfoE loc_461 (!{PtrOp} (LocInfoE loc_462 ("s")))) at{struct_vm_state} "pc") <-{ PtrOp }
          LocInfoE loc_463 ((LocInfoE loc_464 (use{PtrOp} (LocInfoE loc_465 ((LocInfoE loc_466 (!{PtrOp} (LocInfoE loc_467 ("s")))) at{struct_vm_state} "pc")))) at_neg_offset{it_layout i32, PtrOp, IntOp i32} (LocInfoE loc_468 (i2v 1 i32))) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.
End code.
