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
  Definition loc_11 : location_info := LocationInfo file_1 856 40 857 32.
  Definition loc_12 : location_info := LocationInfo file_1 858 8 858 67.
  Definition loc_13 : location_info := LocationInfo file_1 859 8 859 18.
  Definition loc_14 : location_info := LocationInfo file_1 859 19 859 29.
  Definition loc_15 : location_info := LocationInfo file_1 859 19 859 26.
  Definition loc_16 : location_info := LocationInfo file_1 859 20 859 21.
  Definition loc_17 : location_info := LocationInfo file_1 859 20 859 21.
  Definition loc_18 : location_info := LocationInfo file_1 859 8 859 15.
  Definition loc_19 : location_info := LocationInfo file_1 859 9 859 10.
  Definition loc_20 : location_info := LocationInfo file_1 859 9 859 10.
  Definition loc_21 : location_info := LocationInfo file_1 858 8 858 19.
  Definition loc_22 : location_info := LocationInfo file_1 858 8 858 19.
  Definition loc_23 : location_info := LocationInfo file_1 858 20 858 56.
  Definition loc_24 : location_info := LocationInfo file_1 858 21 858 56.
  Definition loc_25 : location_info := LocationInfo file_1 858 21 858 56.
  Definition loc_26 : location_info := LocationInfo file_1 858 22 858 44.
  Definition loc_27 : location_info := LocationInfo file_1 858 32 858 43.
  Definition loc_28 : location_info := LocationInfo file_1 858 32 858 43.
  Definition loc_29 : location_info := LocationInfo file_1 858 34 858 35.
  Definition loc_30 : location_info := LocationInfo file_1 858 34 858 35.
  Definition loc_31 : location_info := LocationInfo file_1 858 46 858 54.
  Definition loc_32 : location_info := LocationInfo file_1 858 46 858 54.
  Definition loc_33 : location_info := LocationInfo file_1 858 47 858 54.
  Definition loc_34 : location_info := LocationInfo file_1 858 47 858 54.
  Definition loc_35 : location_info := LocationInfo file_1 858 48 858 49.
  Definition loc_36 : location_info := LocationInfo file_1 858 48 858 49.
  Definition loc_37 : location_info := LocationInfo file_1 858 57 858 65.
  Definition loc_38 : location_info := LocationInfo file_1 858 57 858 65.
  Definition loc_39 : location_info := LocationInfo file_1 858 58 858 65.
  Definition loc_40 : location_info := LocationInfo file_1 858 58 858 65.
  Definition loc_41 : location_info := LocationInfo file_1 858 59 858 60.
  Definition loc_42 : location_info := LocationInfo file_1 858 59 858 60.
  Definition loc_45 : location_info := LocationInfo file_1 866 10 866 50.
  Definition loc_46 : location_info := LocationInfo file_1 868 10 868 59.
  Definition loc_47 : location_info := LocationInfo file_1 869 10 869 78.
  Definition loc_48 : location_info := LocationInfo file_1 870 10 870 78.
  Definition loc_49 : location_info := LocationInfo file_1 872 10 872 32.
  Definition loc_50 : location_info := LocationInfo file_1 873 10 873 31.
  Definition loc_51 : location_info := LocationInfo file_1 873 10 873 18.
  Definition loc_52 : location_info := LocationInfo file_1 873 11 873 18.
  Definition loc_53 : location_info := LocationInfo file_1 873 11 873 18.
  Definition loc_54 : location_info := LocationInfo file_1 873 12 873 13.
  Definition loc_55 : location_info := LocationInfo file_1 873 12 873 13.
  Definition loc_56 : location_info := LocationInfo file_1 873 21 873 30.
  Definition loc_57 : location_info := LocationInfo file_1 873 21 873 30.
  Definition loc_58 : location_info := LocationInfo file_1 873 22 873 23.
  Definition loc_59 : location_info := LocationInfo file_1 873 22 873 23.
  Definition loc_60 : location_info := LocationInfo file_1 872 10 872 17.
  Definition loc_61 : location_info := LocationInfo file_1 872 11 872 12.
  Definition loc_62 : location_info := LocationInfo file_1 872 11 872 12.
  Definition loc_63 : location_info := LocationInfo file_1 872 20 872 31.
  Definition loc_64 : location_info := LocationInfo file_1 872 20 872 27.
  Definition loc_65 : location_info := LocationInfo file_1 872 20 872 27.
  Definition loc_66 : location_info := LocationInfo file_1 872 21 872 22.
  Definition loc_67 : location_info := LocationInfo file_1 872 21 872 22.
  Definition loc_68 : location_info := LocationInfo file_1 872 30 872 31.
  Definition loc_69 : location_info := LocationInfo file_1 870 10 870 38.
  Definition loc_70 : location_info := LocationInfo file_1 870 10 870 38.
  Definition loc_71 : location_info := LocationInfo file_1 870 11 870 33.
  Definition loc_72 : location_info := LocationInfo file_1 870 21 870 32.
  Definition loc_73 : location_info := LocationInfo file_1 870 21 870 32.
  Definition loc_74 : location_info := LocationInfo file_1 870 23 870 24.
  Definition loc_75 : location_info := LocationInfo file_1 870 23 870 24.
  Definition loc_76 : location_info := LocationInfo file_1 870 35 870 36.
  Definition loc_77 : location_info := LocationInfo file_1 870 41 870 77.
  Definition loc_78 : location_info := LocationInfo file_1 870 42 870 72.
  Definition loc_79 : location_info := LocationInfo file_1 870 51 870 72.
  Definition loc_80 : location_info := LocationInfo file_1 870 53 870 65.
  Definition loc_81 : location_info := LocationInfo file_1 870 62 870 65.
  Definition loc_82 : location_info := LocationInfo file_1 870 69 870 70.
  Definition loc_83 : location_info := LocationInfo file_1 870 75 870 76.
  Definition loc_84 : location_info := LocationInfo file_1 869 10 869 38.
  Definition loc_85 : location_info := LocationInfo file_1 869 10 869 38.
  Definition loc_86 : location_info := LocationInfo file_1 869 11 869 33.
  Definition loc_87 : location_info := LocationInfo file_1 869 21 869 32.
  Definition loc_88 : location_info := LocationInfo file_1 869 21 869 32.
  Definition loc_89 : location_info := LocationInfo file_1 869 23 869 24.
  Definition loc_90 : location_info := LocationInfo file_1 869 23 869 24.
  Definition loc_91 : location_info := LocationInfo file_1 869 35 869 36.
  Definition loc_92 : location_info := LocationInfo file_1 869 41 869 77.
  Definition loc_93 : location_info := LocationInfo file_1 869 42 869 72.
  Definition loc_94 : location_info := LocationInfo file_1 869 51 869 72.
  Definition loc_95 : location_info := LocationInfo file_1 869 53 869 65.
  Definition loc_96 : location_info := LocationInfo file_1 869 62 869 65.
  Definition loc_97 : location_info := LocationInfo file_1 869 69 869 70.
  Definition loc_98 : location_info := LocationInfo file_1 869 75 869 76.
  Definition loc_99 : location_info := LocationInfo file_1 868 10 868 38.
  Definition loc_100 : location_info := LocationInfo file_1 868 10 868 38.
  Definition loc_101 : location_info := LocationInfo file_1 868 11 868 33.
  Definition loc_102 : location_info := LocationInfo file_1 868 21 868 32.
  Definition loc_103 : location_info := LocationInfo file_1 868 21 868 32.
  Definition loc_104 : location_info := LocationInfo file_1 868 23 868 24.
  Definition loc_105 : location_info := LocationInfo file_1 868 23 868 24.
  Definition loc_106 : location_info := LocationInfo file_1 868 35 868 36.
  Definition loc_107 : location_info := LocationInfo file_1 868 41 868 58.
  Definition loc_108 : location_info := LocationInfo file_1 868 48 868 58.
  Definition loc_109 : location_info := LocationInfo file_1 868 48 868 58.
  Definition loc_110 : location_info := LocationInfo file_1 866 10 866 19.
  Definition loc_111 : location_info := LocationInfo file_1 866 11 866 12.
  Definition loc_112 : location_info := LocationInfo file_1 866 11 866 12.
  Definition loc_113 : location_info := LocationInfo file_1 866 22 866 49.
  Definition loc_114 : location_info := LocationInfo file_1 866 22 866 38.
  Definition loc_115 : location_info := LocationInfo file_1 866 22 866 38.
  Definition loc_116 : location_info := LocationInfo file_1 866 39 866 40.
  Definition loc_117 : location_info := LocationInfo file_1 866 39 866 40.
  Definition loc_118 : location_info := LocationInfo file_1 866 42 866 43.
  Definition loc_119 : location_info := LocationInfo file_1 866 45 866 48.
  Definition loc_122 : location_info := LocationInfo file_1 879 8 879 14.
  Definition loc_123 : location_info := LocationInfo file_1 881 12 881 15.
  Definition loc_124 : location_info := LocationInfo file_1 881 8 883 9.
  Definition loc_125 : location_info := LocationInfo file_1 881 33 883 9.
  Definition loc_126 : location_info := LocationInfo file_1 882 10 882 36.
  Definition loc_127 : location_info := LocationInfo file_1 881 8 883 9.
  Definition loc_128 : location_info := LocationInfo file_1 881 28 881 31.
  Definition loc_129 : location_info := LocationInfo file_1 881 28 881 29.
  Definition loc_130 : location_info := LocationInfo file_1 882 10 882 32.
  Definition loc_131 : location_info := LocationInfo file_1 882 10 882 32.
  Definition loc_132 : location_info := LocationInfo file_1 882 33 882 34.
  Definition loc_133 : location_info := LocationInfo file_1 882 33 882 34.
  Definition loc_134 : location_info := LocationInfo file_1 881 17 881 26.
  Definition loc_135 : location_info := LocationInfo file_1 881 17 881 18.
  Definition loc_136 : location_info := LocationInfo file_1 881 17 881 18.
  Definition loc_137 : location_info := LocationInfo file_1 881 21 881 26.
  Definition loc_138 : location_info := LocationInfo file_1 881 21 881 26.
  Definition loc_139 : location_info := LocationInfo file_1 881 12 881 13.
  Definition loc_140 : location_info := LocationInfo file_1 881 14 881 15.
  Definition loc_143 : location_info := LocationInfo file_1 890 12 890 18.
  Definition loc_144 : location_info := LocationInfo file_1 892 12 892 55.
  Definition loc_145 : location_info := LocationInfo file_1 893 17 893 22.
  Definition loc_146 : location_info := LocationInfo file_1 893 12 893 80.
  Definition loc_147 : location_info := LocationInfo file_1 894 12 894 59.
  Definition loc_148 : location_info := LocationInfo file_1 895 17 895 30.
  Definition loc_149 : location_info := LocationInfo file_1 895 12 895 97.
  Definition loc_150 : location_info := LocationInfo file_1 895 12 895 97.
  Definition loc_151 : location_info := LocationInfo file_1 895 57 895 97.
  Definition loc_152 : location_info := LocationInfo file_1 895 12 895 97.
  Definition loc_153 : location_info := LocationInfo file_1 895 52 895 55.
  Definition loc_154 : location_info := LocationInfo file_1 895 54 895 55.
  Definition loc_155 : location_info := LocationInfo file_1 895 52 895 55.
  Definition loc_156 : location_info := LocationInfo file_1 895 52 895 55.
  Definition loc_157 : location_info := LocationInfo file_1 895 54 895 55.
  Definition loc_159 : location_info := LocationInfo file_1 895 57 895 89.
  Definition loc_160 : location_info := LocationInfo file_1 895 57 895 89.
  Definition loc_161 : location_info := LocationInfo file_1 895 58 895 80.
  Definition loc_162 : location_info := LocationInfo file_1 895 68 895 79.
  Definition loc_163 : location_info := LocationInfo file_1 895 68 895 79.
  Definition loc_164 : location_info := LocationInfo file_1 895 70 895 71.
  Definition loc_165 : location_info := LocationInfo file_1 895 70 895 71.
  Definition loc_166 : location_info := LocationInfo file_1 895 82 895 87.
  Definition loc_167 : location_info := LocationInfo file_1 895 82 895 83.
  Definition loc_168 : location_info := LocationInfo file_1 895 82 895 83.
  Definition loc_169 : location_info := LocationInfo file_1 895 86 895 87.
  Definition loc_170 : location_info := LocationInfo file_1 895 92 895 96.
  Definition loc_171 : location_info := LocationInfo file_1 895 92 895 96.
  Definition loc_172 : location_info := LocationInfo file_1 895 92 895 96.
  Definition loc_173 : location_info := LocationInfo file_1 895 92 895 93.
  Definition loc_174 : location_info := LocationInfo file_1 895 92 895 93.
  Definition loc_175 : location_info := LocationInfo file_1 895 94 895 95.
  Definition loc_176 : location_info := LocationInfo file_1 895 94 895 95.
  Definition loc_177 : location_info := LocationInfo file_1 895 32 895 50.
  Definition loc_178 : location_info := LocationInfo file_1 895 32 895 33.
  Definition loc_179 : location_info := LocationInfo file_1 895 32 895 33.
  Definition loc_180 : location_info := LocationInfo file_1 895 37 895 50.
  Definition loc_181 : location_info := LocationInfo file_1 895 37 895 42.
  Definition loc_182 : location_info := LocationInfo file_1 895 37 895 42.
  Definition loc_183 : location_info := LocationInfo file_1 895 45 895 50.
  Definition loc_184 : location_info := LocationInfo file_1 895 45 895 50.
  Definition loc_185 : location_info := LocationInfo file_1 895 17 895 18.
  Definition loc_186 : location_info := LocationInfo file_1 895 21 895 30.
  Definition loc_187 : location_info := LocationInfo file_1 895 21 895 26.
  Definition loc_188 : location_info := LocationInfo file_1 895 21 895 26.
  Definition loc_189 : location_info := LocationInfo file_1 895 29 895 30.
  Definition loc_190 : location_info := LocationInfo file_1 894 12 894 47.
  Definition loc_191 : location_info := LocationInfo file_1 894 12 894 47.
  Definition loc_192 : location_info := LocationInfo file_1 894 13 894 35.
  Definition loc_193 : location_info := LocationInfo file_1 894 23 894 34.
  Definition loc_194 : location_info := LocationInfo file_1 894 23 894 34.
  Definition loc_195 : location_info := LocationInfo file_1 894 25 894 26.
  Definition loc_196 : location_info := LocationInfo file_1 894 25 894 26.
  Definition loc_197 : location_info := LocationInfo file_1 894 37 894 45.
  Definition loc_198 : location_info := LocationInfo file_1 894 37 894 41.
  Definition loc_199 : location_info := LocationInfo file_1 894 37 894 41.
  Definition loc_200 : location_info := LocationInfo file_1 894 44 894 45.
  Definition loc_201 : location_info := LocationInfo file_1 894 50 894 58.
  Definition loc_202 : location_info := LocationInfo file_1 894 50 894 58.
  Definition loc_203 : location_info := LocationInfo file_1 894 50 894 58.
  Definition loc_204 : location_info := LocationInfo file_1 894 50 894 51.
  Definition loc_205 : location_info := LocationInfo file_1 894 50 894 51.
  Definition loc_206 : location_info := LocationInfo file_1 894 52 894 57.
  Definition loc_207 : location_info := LocationInfo file_1 894 52 894 57.
  Definition loc_208 : location_info := LocationInfo file_1 893 12 893 80.
  Definition loc_209 : location_info := LocationInfo file_1 893 40 893 80.
  Definition loc_210 : location_info := LocationInfo file_1 893 12 893 80.
  Definition loc_211 : location_info := LocationInfo file_1 893 35 893 38.
  Definition loc_212 : location_info := LocationInfo file_1 893 37 893 38.
  Definition loc_213 : location_info := LocationInfo file_1 893 35 893 38.
  Definition loc_214 : location_info := LocationInfo file_1 893 35 893 38.
  Definition loc_215 : location_info := LocationInfo file_1 893 37 893 38.
  Definition loc_217 : location_info := LocationInfo file_1 893 40 893 72.
  Definition loc_218 : location_info := LocationInfo file_1 893 40 893 72.
  Definition loc_219 : location_info := LocationInfo file_1 893 41 893 63.
  Definition loc_220 : location_info := LocationInfo file_1 893 51 893 62.
  Definition loc_221 : location_info := LocationInfo file_1 893 51 893 62.
  Definition loc_222 : location_info := LocationInfo file_1 893 53 893 54.
  Definition loc_223 : location_info := LocationInfo file_1 893 53 893 54.
  Definition loc_224 : location_info := LocationInfo file_1 893 65 893 70.
  Definition loc_225 : location_info := LocationInfo file_1 893 65 893 66.
  Definition loc_226 : location_info := LocationInfo file_1 893 65 893 66.
  Definition loc_227 : location_info := LocationInfo file_1 893 69 893 70.
  Definition loc_228 : location_info := LocationInfo file_1 893 75 893 79.
  Definition loc_229 : location_info := LocationInfo file_1 893 75 893 79.
  Definition loc_230 : location_info := LocationInfo file_1 893 75 893 79.
  Definition loc_231 : location_info := LocationInfo file_1 893 75 893 76.
  Definition loc_232 : location_info := LocationInfo file_1 893 75 893 76.
  Definition loc_233 : location_info := LocationInfo file_1 893 77 893 78.
  Definition loc_234 : location_info := LocationInfo file_1 893 77 893 78.
  Definition loc_235 : location_info := LocationInfo file_1 893 24 893 33.
  Definition loc_236 : location_info := LocationInfo file_1 893 24 893 25.
  Definition loc_237 : location_info := LocationInfo file_1 893 24 893 25.
  Definition loc_238 : location_info := LocationInfo file_1 893 28 893 33.
  Definition loc_239 : location_info := LocationInfo file_1 893 28 893 33.
  Definition loc_240 : location_info := LocationInfo file_1 893 17 893 18.
  Definition loc_241 : location_info := LocationInfo file_1 893 21 893 22.
  Definition loc_242 : location_info := LocationInfo file_1 892 12 892 21.
  Definition loc_243 : location_info := LocationInfo file_1 892 13 892 14.
  Definition loc_244 : location_info := LocationInfo file_1 892 13 892 14.
  Definition loc_245 : location_info := LocationInfo file_1 892 24 892 54.
  Definition loc_246 : location_info := LocationInfo file_1 892 24 892 40.
  Definition loc_247 : location_info := LocationInfo file_1 892 24 892 40.
  Definition loc_248 : location_info := LocationInfo file_1 892 41 892 42.
  Definition loc_249 : location_info := LocationInfo file_1 892 41 892 42.
  Definition loc_250 : location_info := LocationInfo file_1 892 44 892 48.
  Definition loc_251 : location_info := LocationInfo file_1 892 44 892 48.
  Definition loc_252 : location_info := LocationInfo file_1 892 50 892 53.
  Definition loc_255 : location_info := LocationInfo file_1 900 12 900 18.
  Definition loc_256 : location_info := LocationInfo file_1 901 12 901 50.
  Definition loc_257 : location_info := LocationInfo file_1 902 17 902 22.
  Definition loc_258 : location_info := LocationInfo file_1 902 12 902 97.
  Definition loc_259 : location_info := LocationInfo file_1 903 12 903 76.
  Definition loc_260 : location_info := LocationInfo file_1 904 17 904 30.
  Definition loc_261 : location_info := LocationInfo file_1 904 12 904 114.
  Definition loc_262 : location_info := LocationInfo file_1 904 12 904 114.
  Definition loc_263 : location_info := LocationInfo file_1 904 57 904 114.
  Definition loc_264 : location_info := LocationInfo file_1 904 12 904 114.
  Definition loc_265 : location_info := LocationInfo file_1 904 52 904 55.
  Definition loc_266 : location_info := LocationInfo file_1 904 54 904 55.
  Definition loc_267 : location_info := LocationInfo file_1 904 52 904 55.
  Definition loc_268 : location_info := LocationInfo file_1 904 52 904 55.
  Definition loc_269 : location_info := LocationInfo file_1 904 54 904 55.
  Definition loc_271 : location_info := LocationInfo file_1 904 57 904 72.
  Definition loc_272 : location_info := LocationInfo file_1 904 57 904 72.
  Definition loc_273 : location_info := LocationInfo file_1 904 73 904 106.
  Definition loc_274 : location_info := LocationInfo file_1 904 74 904 106.
  Definition loc_275 : location_info := LocationInfo file_1 904 74 904 106.
  Definition loc_276 : location_info := LocationInfo file_1 904 75 904 97.
  Definition loc_277 : location_info := LocationInfo file_1 904 85 904 96.
  Definition loc_278 : location_info := LocationInfo file_1 904 85 904 96.
  Definition loc_279 : location_info := LocationInfo file_1 904 87 904 88.
  Definition loc_280 : location_info := LocationInfo file_1 904 87 904 88.
  Definition loc_281 : location_info := LocationInfo file_1 904 99 904 104.
  Definition loc_282 : location_info := LocationInfo file_1 904 99 904 100.
  Definition loc_283 : location_info := LocationInfo file_1 904 99 904 100.
  Definition loc_284 : location_info := LocationInfo file_1 904 103 904 104.
  Definition loc_285 : location_info := LocationInfo file_1 904 108 904 112.
  Definition loc_286 : location_info := LocationInfo file_1 904 108 904 112.
  Definition loc_287 : location_info := LocationInfo file_1 904 108 904 112.
  Definition loc_288 : location_info := LocationInfo file_1 904 108 904 109.
  Definition loc_289 : location_info := LocationInfo file_1 904 108 904 109.
  Definition loc_290 : location_info := LocationInfo file_1 904 110 904 111.
  Definition loc_291 : location_info := LocationInfo file_1 904 110 904 111.
  Definition loc_292 : location_info := LocationInfo file_1 904 32 904 50.
  Definition loc_293 : location_info := LocationInfo file_1 904 32 904 33.
  Definition loc_294 : location_info := LocationInfo file_1 904 32 904 33.
  Definition loc_295 : location_info := LocationInfo file_1 904 37 904 50.
  Definition loc_296 : location_info := LocationInfo file_1 904 37 904 42.
  Definition loc_297 : location_info := LocationInfo file_1 904 37 904 42.
  Definition loc_298 : location_info := LocationInfo file_1 904 45 904 50.
  Definition loc_299 : location_info := LocationInfo file_1 904 45 904 50.
  Definition loc_300 : location_info := LocationInfo file_1 904 17 904 18.
  Definition loc_301 : location_info := LocationInfo file_1 904 21 904 30.
  Definition loc_302 : location_info := LocationInfo file_1 904 21 904 26.
  Definition loc_303 : location_info := LocationInfo file_1 904 21 904 26.
  Definition loc_304 : location_info := LocationInfo file_1 904 29 904 30.
  Definition loc_305 : location_info := LocationInfo file_1 903 12 903 27.
  Definition loc_306 : location_info := LocationInfo file_1 903 12 903 27.
  Definition loc_307 : location_info := LocationInfo file_1 903 28 903 64.
  Definition loc_308 : location_info := LocationInfo file_1 903 29 903 64.
  Definition loc_309 : location_info := LocationInfo file_1 903 29 903 64.
  Definition loc_310 : location_info := LocationInfo file_1 903 30 903 52.
  Definition loc_311 : location_info := LocationInfo file_1 903 40 903 51.
  Definition loc_312 : location_info := LocationInfo file_1 903 40 903 51.
  Definition loc_313 : location_info := LocationInfo file_1 903 42 903 43.
  Definition loc_314 : location_info := LocationInfo file_1 903 42 903 43.
  Definition loc_315 : location_info := LocationInfo file_1 903 54 903 62.
  Definition loc_316 : location_info := LocationInfo file_1 903 54 903 58.
  Definition loc_317 : location_info := LocationInfo file_1 903 54 903 58.
  Definition loc_318 : location_info := LocationInfo file_1 903 61 903 62.
  Definition loc_319 : location_info := LocationInfo file_1 903 66 903 74.
  Definition loc_320 : location_info := LocationInfo file_1 903 66 903 74.
  Definition loc_321 : location_info := LocationInfo file_1 903 66 903 74.
  Definition loc_322 : location_info := LocationInfo file_1 903 66 903 67.
  Definition loc_323 : location_info := LocationInfo file_1 903 66 903 67.
  Definition loc_324 : location_info := LocationInfo file_1 903 68 903 73.
  Definition loc_325 : location_info := LocationInfo file_1 903 68 903 73.
  Definition loc_326 : location_info := LocationInfo file_1 902 12 902 97.
  Definition loc_327 : location_info := LocationInfo file_1 902 40 902 97.
  Definition loc_328 : location_info := LocationInfo file_1 902 12 902 97.
  Definition loc_329 : location_info := LocationInfo file_1 902 35 902 38.
  Definition loc_330 : location_info := LocationInfo file_1 902 37 902 38.
  Definition loc_331 : location_info := LocationInfo file_1 902 35 902 38.
  Definition loc_332 : location_info := LocationInfo file_1 902 35 902 38.
  Definition loc_333 : location_info := LocationInfo file_1 902 37 902 38.
  Definition loc_335 : location_info := LocationInfo file_1 902 40 902 55.
  Definition loc_336 : location_info := LocationInfo file_1 902 40 902 55.
  Definition loc_337 : location_info := LocationInfo file_1 902 56 902 89.
  Definition loc_338 : location_info := LocationInfo file_1 902 57 902 89.
  Definition loc_339 : location_info := LocationInfo file_1 902 57 902 89.
  Definition loc_340 : location_info := LocationInfo file_1 902 58 902 80.
  Definition loc_341 : location_info := LocationInfo file_1 902 68 902 79.
  Definition loc_342 : location_info := LocationInfo file_1 902 68 902 79.
  Definition loc_343 : location_info := LocationInfo file_1 902 70 902 71.
  Definition loc_344 : location_info := LocationInfo file_1 902 70 902 71.
  Definition loc_345 : location_info := LocationInfo file_1 902 82 902 87.
  Definition loc_346 : location_info := LocationInfo file_1 902 82 902 83.
  Definition loc_347 : location_info := LocationInfo file_1 902 82 902 83.
  Definition loc_348 : location_info := LocationInfo file_1 902 86 902 87.
  Definition loc_349 : location_info := LocationInfo file_1 902 91 902 95.
  Definition loc_350 : location_info := LocationInfo file_1 902 91 902 95.
  Definition loc_351 : location_info := LocationInfo file_1 902 91 902 95.
  Definition loc_352 : location_info := LocationInfo file_1 902 91 902 92.
  Definition loc_353 : location_info := LocationInfo file_1 902 91 902 92.
  Definition loc_354 : location_info := LocationInfo file_1 902 93 902 94.
  Definition loc_355 : location_info := LocationInfo file_1 902 93 902 94.
  Definition loc_356 : location_info := LocationInfo file_1 902 24 902 33.
  Definition loc_357 : location_info := LocationInfo file_1 902 24 902 25.
  Definition loc_358 : location_info := LocationInfo file_1 902 24 902 25.
  Definition loc_359 : location_info := LocationInfo file_1 902 28 902 33.
  Definition loc_360 : location_info := LocationInfo file_1 902 28 902 33.
  Definition loc_361 : location_info := LocationInfo file_1 902 17 902 18.
  Definition loc_362 : location_info := LocationInfo file_1 902 21 902 22.
  Definition loc_363 : location_info := LocationInfo file_1 901 12 901 21.
  Definition loc_364 : location_info := LocationInfo file_1 901 13 901 14.
  Definition loc_365 : location_info := LocationInfo file_1 901 13 901 14.
  Definition loc_366 : location_info := LocationInfo file_1 901 24 901 49.
  Definition loc_367 : location_info := LocationInfo file_1 901 24 901 38.
  Definition loc_368 : location_info := LocationInfo file_1 901 24 901 38.
  Definition loc_369 : location_info := LocationInfo file_1 901 39 901 43.
  Definition loc_370 : location_info := LocationInfo file_1 901 39 901 43.
  Definition loc_371 : location_info := LocationInfo file_1 901 45 901 48.
  Definition loc_374 : location_info := LocationInfo file_1 910 10 916 11.
  Definition loc_375 : location_info := LocationInfo file_1 918 10 918 69.
  Definition loc_376 : location_info := LocationInfo file_1 919 10 919 78.
  Definition loc_377 : location_info := LocationInfo file_1 919 10 919 38.
  Definition loc_378 : location_info := LocationInfo file_1 919 10 919 38.
  Definition loc_379 : location_info := LocationInfo file_1 919 11 919 33.
  Definition loc_380 : location_info := LocationInfo file_1 919 21 919 32.
  Definition loc_381 : location_info := LocationInfo file_1 919 21 919 32.
  Definition loc_382 : location_info := LocationInfo file_1 919 23 919 24.
  Definition loc_383 : location_info := LocationInfo file_1 919 23 919 24.
  Definition loc_384 : location_info := LocationInfo file_1 919 35 919 36.
  Definition loc_385 : location_info := LocationInfo file_1 919 41 919 77.
  Definition loc_386 : location_info := LocationInfo file_1 919 42 919 72.
  Definition loc_387 : location_info := LocationInfo file_1 919 51 919 72.
  Definition loc_388 : location_info := LocationInfo file_1 919 53 919 65.
  Definition loc_389 : location_info := LocationInfo file_1 919 62 919 65.
  Definition loc_390 : location_info := LocationInfo file_1 919 69 919 70.
  Definition loc_391 : location_info := LocationInfo file_1 919 75 919 76.
  Definition loc_392 : location_info := LocationInfo file_1 918 10 918 38.
  Definition loc_393 : location_info := LocationInfo file_1 918 10 918 38.
  Definition loc_394 : location_info := LocationInfo file_1 918 11 918 33.
  Definition loc_395 : location_info := LocationInfo file_1 918 21 918 32.
  Definition loc_396 : location_info := LocationInfo file_1 918 21 918 32.
  Definition loc_397 : location_info := LocationInfo file_1 918 23 918 24.
  Definition loc_398 : location_info := LocationInfo file_1 918 23 918 24.
  Definition loc_399 : location_info := LocationInfo file_1 918 35 918 36.
  Definition loc_400 : location_info := LocationInfo file_1 918 41 918 68.
  Definition loc_401 : location_info := LocationInfo file_1 918 48 918 68.
  Definition loc_402 : location_info := LocationInfo file_1 918 49 918 56.
  Definition loc_403 : location_info := LocationInfo file_1 918 49 918 56.
  Definition loc_404 : location_info := LocationInfo file_1 918 50 918 51.
  Definition loc_405 : location_info := LocationInfo file_1 918 50 918 51.
  Definition loc_406 : location_info := LocationInfo file_1 918 57 918 67.
  Definition loc_407 : location_info := LocationInfo file_1 918 57 918 67.
  Definition loc_408 : location_info := LocationInfo file_1 918 57 918 67.
  Definition loc_409 : location_info := LocationInfo file_1 918 57 918 64.
  Definition loc_410 : location_info := LocationInfo file_1 918 57 918 64.
  Definition loc_411 : location_info := LocationInfo file_1 918 58 918 59.
  Definition loc_412 : location_info := LocationInfo file_1 918 58 918 59.
  Definition loc_413 : location_info := LocationInfo file_1 918 65 918 66.
  Definition loc_414 : location_info := LocationInfo file_1 918 65 918 66.
  Definition loc_415 : location_info := LocationInfo file_1 910 27 913 11.
  Definition loc_416 : location_info := LocationInfo file_1 912 12 912 62.
  Definition loc_417 : location_info := LocationInfo file_1 912 12 912 35.
  Definition loc_418 : location_info := LocationInfo file_1 912 12 912 35.
  Definition loc_419 : location_info := LocationInfo file_1 912 36 912 37.
  Definition loc_420 : location_info := LocationInfo file_1 912 36 912 37.
  Definition loc_421 : location_info := LocationInfo file_1 912 39 912 40.
  Definition loc_422 : location_info := LocationInfo file_1 912 39 912 40.
  Definition loc_423 : location_info := LocationInfo file_1 912 42 912 47.
  Definition loc_424 : location_info := LocationInfo file_1 912 42 912 47.
  Definition loc_425 : location_info := LocationInfo file_1 912 49 912 54.
  Definition loc_426 : location_info := LocationInfo file_1 912 49 912 54.
  Definition loc_427 : location_info := LocationInfo file_1 912 56 912 60.
  Definition loc_428 : location_info := LocationInfo file_1 912 56 912 60.
  Definition loc_429 : location_info := LocationInfo file_1 913 17 916 11.
  Definition loc_430 : location_info := LocationInfo file_1 915 12 915 60.
  Definition loc_431 : location_info := LocationInfo file_1 915 12 915 33.
  Definition loc_432 : location_info := LocationInfo file_1 915 12 915 33.
  Definition loc_433 : location_info := LocationInfo file_1 915 34 915 35.
  Definition loc_434 : location_info := LocationInfo file_1 915 34 915 35.
  Definition loc_435 : location_info := LocationInfo file_1 915 37 915 38.
  Definition loc_436 : location_info := LocationInfo file_1 915 37 915 38.
  Definition loc_437 : location_info := LocationInfo file_1 915 40 915 45.
  Definition loc_438 : location_info := LocationInfo file_1 915 40 915 45.
  Definition loc_439 : location_info := LocationInfo file_1 915 47 915 52.
  Definition loc_440 : location_info := LocationInfo file_1 915 47 915 52.
  Definition loc_441 : location_info := LocationInfo file_1 915 54 915 58.
  Definition loc_442 : location_info := LocationInfo file_1 915 54 915 58.
  Definition loc_443 : location_info := LocationInfo file_1 910 14 910 25.
  Definition loc_444 : location_info := LocationInfo file_1 910 14 910 18.
  Definition loc_445 : location_info := LocationInfo file_1 910 14 910 18.
  Definition loc_446 : location_info := LocationInfo file_1 910 22 910 25.
  Definition loc_449 : location_info := LocationInfo file_1 925 10 925 22.
  Definition loc_450 : location_info := LocationInfo file_1 927 10 927 62.
  Definition loc_451 : location_info := LocationInfo file_1 929 10 929 44.
  Definition loc_452 : location_info := LocationInfo file_1 930 10 930 47.
  Definition loc_453 : location_info := LocationInfo file_1 932 10 932 55.
  Definition loc_454 : location_info := LocationInfo file_1 932 10 932 21.
  Definition loc_455 : location_info := LocationInfo file_1 932 10 932 21.
  Definition loc_456 : location_info := LocationInfo file_1 932 22 932 46.
  Definition loc_457 : location_info := LocationInfo file_1 932 23 932 46.
  Definition loc_458 : location_info := LocationInfo file_1 932 23 932 46.
  Definition loc_459 : location_info := LocationInfo file_1 932 24 932 41.
  Definition loc_460 : location_info := LocationInfo file_1 932 34 932 40.
  Definition loc_461 : location_info := LocationInfo file_1 932 34 932 40.
  Definition loc_462 : location_info := LocationInfo file_1 932 34 932 40.
  Definition loc_463 : location_info := LocationInfo file_1 932 35 932 36.
  Definition loc_464 : location_info := LocationInfo file_1 932 35 932 36.
  Definition loc_465 : location_info := LocationInfo file_1 932 37 932 38.
  Definition loc_466 : location_info := LocationInfo file_1 932 37 932 38.
  Definition loc_467 : location_info := LocationInfo file_1 932 43 932 44.
  Definition loc_468 : location_info := LocationInfo file_1 932 48 932 53.
  Definition loc_469 : location_info := LocationInfo file_1 932 48 932 53.
  Definition loc_470 : location_info := LocationInfo file_1 930 10 930 34.
  Definition loc_471 : location_info := LocationInfo file_1 930 10 930 34.
  Definition loc_472 : location_info := LocationInfo file_1 930 11 930 29.
  Definition loc_473 : location_info := LocationInfo file_1 930 21 930 28.
  Definition loc_474 : location_info := LocationInfo file_1 930 21 930 28.
  Definition loc_475 : location_info := LocationInfo file_1 930 31 930 32.
  Definition loc_476 : location_info := LocationInfo file_1 930 37 930 46.
  Definition loc_477 : location_info := LocationInfo file_1 930 37 930 46.
  Definition loc_478 : location_info := LocationInfo file_1 930 38 930 39.
  Definition loc_479 : location_info := LocationInfo file_1 930 38 930 39.
  Definition loc_480 : location_info := LocationInfo file_1 929 10 929 15.
  Definition loc_481 : location_info := LocationInfo file_1 929 18 929 43.
  Definition loc_482 : location_info := LocationInfo file_1 929 18 929 34.
  Definition loc_483 : location_info := LocationInfo file_1 929 18 929 34.
  Definition loc_484 : location_info := LocationInfo file_1 929 35 929 36.
  Definition loc_485 : location_info := LocationInfo file_1 929 35 929 36.
  Definition loc_486 : location_info := LocationInfo file_1 929 38 929 39.
  Definition loc_487 : location_info := LocationInfo file_1 929 41 929 42.
  Definition loc_488 : location_info := LocationInfo file_1 927 10 927 32.
  Definition loc_489 : location_info := LocationInfo file_1 927 10 927 32.
  Definition loc_490 : location_info := LocationInfo file_1 927 33 927 34.
  Definition loc_491 : location_info := LocationInfo file_1 927 33 927 34.
  Definition loc_492 : location_info := LocationInfo file_1 927 36 927 37.
  Definition loc_493 : location_info := LocationInfo file_1 927 36 927 37.
  Definition loc_494 : location_info := LocationInfo file_1 927 39 927 44.
  Definition loc_495 : location_info := LocationInfo file_1 927 39 927 44.
  Definition loc_496 : location_info := LocationInfo file_1 927 46 927 51.
  Definition loc_497 : location_info := LocationInfo file_1 927 46 927 51.
  Definition loc_498 : location_info := LocationInfo file_1 927 53 927 57.
  Definition loc_499 : location_info := LocationInfo file_1 927 53 927 57.
  Definition loc_500 : location_info := LocationInfo file_1 927 59 927 60.
  Definition loc_501 : location_info := LocationInfo file_1 927 59 927 60.
  Definition loc_504 : location_info := LocationInfo file_1 938 8 938 14.
  Definition loc_505 : location_info := LocationInfo file_1 940 13 940 16.
  Definition loc_506 : location_info := LocationInfo file_1 940 8 942 9.
  Definition loc_507 : location_info := LocationInfo file_1 940 34 942 9.
  Definition loc_508 : location_info := LocationInfo file_1 941 10 941 61.
  Definition loc_509 : location_info := LocationInfo file_1 940 8 942 9.
  Definition loc_510 : location_info := LocationInfo file_1 940 29 940 32.
  Definition loc_511 : location_info := LocationInfo file_1 940 29 940 30.
  Definition loc_512 : location_info := LocationInfo file_1 941 10 941 31.
  Definition loc_513 : location_info := LocationInfo file_1 941 10 941 31.
  Definition loc_514 : location_info := LocationInfo file_1 941 32 941 33.
  Definition loc_515 : location_info := LocationInfo file_1 941 32 941 33.
  Definition loc_516 : location_info := LocationInfo file_1 941 35 941 36.
  Definition loc_517 : location_info := LocationInfo file_1 941 35 941 36.
  Definition loc_518 : location_info := LocationInfo file_1 941 38 941 43.
  Definition loc_519 : location_info := LocationInfo file_1 941 38 941 43.
  Definition loc_520 : location_info := LocationInfo file_1 941 45 941 50.
  Definition loc_521 : location_info := LocationInfo file_1 941 45 941 50.
  Definition loc_522 : location_info := LocationInfo file_1 941 52 941 56.
  Definition loc_523 : location_info := LocationInfo file_1 941 52 941 56.
  Definition loc_524 : location_info := LocationInfo file_1 941 58 941 59.
  Definition loc_525 : location_info := LocationInfo file_1 941 58 941 59.
  Definition loc_526 : location_info := LocationInfo file_1 940 18 940 27.
  Definition loc_527 : location_info := LocationInfo file_1 940 18 940 19.
  Definition loc_528 : location_info := LocationInfo file_1 940 18 940 19.
  Definition loc_529 : location_info := LocationInfo file_1 940 22 940 27.
  Definition loc_530 : location_info := LocationInfo file_1 940 22 940 27.
  Definition loc_531 : location_info := LocationInfo file_1 940 13 940 14.
  Definition loc_532 : location_info := LocationInfo file_1 940 15 940 16.
  Definition loc_535 : location_info := LocationInfo file_1 948 8 948 17.
  Definition loc_536 : location_info := LocationInfo file_1 949 8 949 18.
  Definition loc_537 : location_info := LocationInfo file_1 952 8 952 40.
  Definition loc_538 : location_info := LocationInfo file_1 953 8 953 25.
  Definition loc_539 : location_info := LocationInfo file_1 955 8 955 30.
  Definition loc_540 : location_info := LocationInfo file_1 956 8 956 29.
  Definition loc_541 : location_info := LocationInfo file_1 960 8 960 42.
  Definition loc_542 : location_info := LocationInfo file_1 963 8 963 20.
  Definition loc_543 : location_info := LocationInfo file_1 964 8 964 33.
  Definition loc_544 : location_info := LocationInfo file_1 966 8 966 57.
  Definition loc_545 : location_info := LocationInfo file_1 967 8 967 25.
  Definition loc_546 : location_info := LocationInfo file_1 968 8 968 29.
  Definition loc_547 : location_info := LocationInfo file_1 969 8 969 40.
  Definition loc_548 : location_info := LocationInfo file_1 969 8 969 15.
  Definition loc_549 : location_info := LocationInfo file_1 969 9 969 10.
  Definition loc_550 : location_info := LocationInfo file_1 969 9 969 10.
  Definition loc_551 : location_info := LocationInfo file_1 969 18 969 39.
  Definition loc_552 : location_info := LocationInfo file_1 969 18 969 31.
  Definition loc_553 : location_info := LocationInfo file_1 969 18 969 27.
  Definition loc_554 : location_info := LocationInfo file_1 969 18 969 19.
  Definition loc_555 : location_info := LocationInfo file_1 969 18 969 19.
  Definition loc_556 : location_info := LocationInfo file_1 969 22 969 27.
  Definition loc_557 : location_info := LocationInfo file_1 969 22 969 27.
  Definition loc_558 : location_info := LocationInfo file_1 969 30 969 31.
  Definition loc_559 : location_info := LocationInfo file_1 969 34 969 39.
  Definition loc_560 : location_info := LocationInfo file_1 969 34 969 39.
  Definition loc_561 : location_info := LocationInfo file_1 968 8 968 17.
  Definition loc_562 : location_info := LocationInfo file_1 968 9 968 10.
  Definition loc_563 : location_info := LocationInfo file_1 968 9 968 10.
  Definition loc_564 : location_info := LocationInfo file_1 968 20 968 28.
  Definition loc_565 : location_info := LocationInfo file_1 968 20 968 28.
  Definition loc_566 : location_info := LocationInfo file_1 968 20 968 28.
  Definition loc_567 : location_info := LocationInfo file_1 968 20 968 21.
  Definition loc_568 : location_info := LocationInfo file_1 968 20 968 21.
  Definition loc_569 : location_info := LocationInfo file_1 968 22 968 27.
  Definition loc_570 : location_info := LocationInfo file_1 968 22 968 27.
  Definition loc_571 : location_info := LocationInfo file_1 967 8 967 15.
  Definition loc_572 : location_info := LocationInfo file_1 967 9 967 10.
  Definition loc_573 : location_info := LocationInfo file_1 967 9 967 10.
  Definition loc_574 : location_info := LocationInfo file_1 967 8 967 25.
  Definition loc_575 : location_info := LocationInfo file_1 967 8 967 25.
  Definition loc_576 : location_info := LocationInfo file_1 967 8 967 15.
  Definition loc_577 : location_info := LocationInfo file_1 967 9 967 10.
  Definition loc_578 : location_info := LocationInfo file_1 967 9 967 10.
  Definition loc_579 : location_info := LocationInfo file_1 967 19 967 24.
  Definition loc_580 : location_info := LocationInfo file_1 967 19 967 24.
  Definition loc_581 : location_info := LocationInfo file_1 966 8 966 30.
  Definition loc_582 : location_info := LocationInfo file_1 966 8 966 30.
  Definition loc_583 : location_info := LocationInfo file_1 966 31 966 32.
  Definition loc_584 : location_info := LocationInfo file_1 966 31 966 32.
  Definition loc_585 : location_info := LocationInfo file_1 966 34 966 35.
  Definition loc_586 : location_info := LocationInfo file_1 966 34 966 35.
  Definition loc_587 : location_info := LocationInfo file_1 966 37 966 42.
  Definition loc_588 : location_info := LocationInfo file_1 966 37 966 42.
  Definition loc_589 : location_info := LocationInfo file_1 966 44 966 49.
  Definition loc_590 : location_info := LocationInfo file_1 966 44 966 49.
  Definition loc_591 : location_info := LocationInfo file_1 966 51 966 55.
  Definition loc_592 : location_info := LocationInfo file_1 966 51 966 55.
  Definition loc_593 : location_info := LocationInfo file_1 964 8 964 12.
  Definition loc_594 : location_info := LocationInfo file_1 964 15 964 32.
  Definition loc_595 : location_info := LocationInfo file_1 964 15 964 28.
  Definition loc_596 : location_info := LocationInfo file_1 964 15 964 20.
  Definition loc_597 : location_info := LocationInfo file_1 964 15 964 20.
  Definition loc_598 : location_info := LocationInfo file_1 964 23 964 28.
  Definition loc_599 : location_info := LocationInfo file_1 964 23 964 28.
  Definition loc_600 : location_info := LocationInfo file_1 964 31 964 32.
  Definition loc_601 : location_info := LocationInfo file_1 963 8 963 9.
  Definition loc_602 : location_info := LocationInfo file_1 963 12 963 19.
  Definition loc_603 : location_info := LocationInfo file_1 963 12 963 19.
  Definition loc_604 : location_info := LocationInfo file_1 963 13 963 14.
  Definition loc_605 : location_info := LocationInfo file_1 963 13 963 14.
  Definition loc_606 : location_info := LocationInfo file_1 960 8 960 31.
  Definition loc_607 : location_info := LocationInfo file_1 960 8 960 31.
  Definition loc_608 : location_info := LocationInfo file_1 960 32 960 33.
  Definition loc_609 : location_info := LocationInfo file_1 960 32 960 33.
  Definition loc_610 : location_info := LocationInfo file_1 960 35 960 40.
  Definition loc_611 : location_info := LocationInfo file_1 960 35 960 40.
  Definition loc_612 : location_info := LocationInfo file_1 956 8 956 16.
  Definition loc_613 : location_info := LocationInfo file_1 956 9 956 16.
  Definition loc_614 : location_info := LocationInfo file_1 956 9 956 16.
  Definition loc_615 : location_info := LocationInfo file_1 956 10 956 11.
  Definition loc_616 : location_info := LocationInfo file_1 956 10 956 11.
  Definition loc_617 : location_info := LocationInfo file_1 956 19 956 28.
  Definition loc_618 : location_info := LocationInfo file_1 956 19 956 28.
  Definition loc_619 : location_info := LocationInfo file_1 956 20 956 21.
  Definition loc_620 : location_info := LocationInfo file_1 956 20 956 21.
  Definition loc_621 : location_info := LocationInfo file_1 955 8 955 15.
  Definition loc_622 : location_info := LocationInfo file_1 955 9 955 10.
  Definition loc_623 : location_info := LocationInfo file_1 955 9 955 10.
  Definition loc_624 : location_info := LocationInfo file_1 955 18 955 29.
  Definition loc_625 : location_info := LocationInfo file_1 955 18 955 25.
  Definition loc_626 : location_info := LocationInfo file_1 955 18 955 25.
  Definition loc_627 : location_info := LocationInfo file_1 955 19 955 20.
  Definition loc_628 : location_info := LocationInfo file_1 955 19 955 20.
  Definition loc_629 : location_info := LocationInfo file_1 955 28 955 29.
  Definition loc_630 : location_info := LocationInfo file_1 953 8 953 15.
  Definition loc_631 : location_info := LocationInfo file_1 953 9 953 10.
  Definition loc_632 : location_info := LocationInfo file_1 953 9 953 10.
  Definition loc_633 : location_info := LocationInfo file_1 953 8 953 25.
  Definition loc_634 : location_info := LocationInfo file_1 953 8 953 25.
  Definition loc_635 : location_info := LocationInfo file_1 953 8 953 15.
  Definition loc_636 : location_info := LocationInfo file_1 953 9 953 10.
  Definition loc_637 : location_info := LocationInfo file_1 953 9 953 10.
  Definition loc_638 : location_info := LocationInfo file_1 953 19 953 24.
  Definition loc_639 : location_info := LocationInfo file_1 953 19 953 24.
  Definition loc_640 : location_info := LocationInfo file_1 952 8 952 29.
  Definition loc_641 : location_info := LocationInfo file_1 952 8 952 29.
  Definition loc_642 : location_info := LocationInfo file_1 952 30 952 31.
  Definition loc_643 : location_info := LocationInfo file_1 952 30 952 31.
  Definition loc_644 : location_info := LocationInfo file_1 952 33 952 38.
  Definition loc_645 : location_info := LocationInfo file_1 952 33 952 38.
  Definition loc_648 : location_info := LocationInfo file_1 974 8 974 29.
  Definition loc_649 : location_info := LocationInfo file_1 975 8 975 18.
  Definition loc_650 : location_info := LocationInfo file_1 977 8 977 29.
  Definition loc_651 : location_info := LocationInfo file_1 978 8 978 18.
  Definition loc_652 : location_info := LocationInfo file_1 980 8 980 29.
  Definition loc_653 : location_info := LocationInfo file_1 981 8 981 18.
  Definition loc_654 : location_info := LocationInfo file_1 982 8 982 24.
  Definition loc_655 : location_info := LocationInfo file_1 983 8 983 18.
  Definition loc_656 : location_info := LocationInfo file_1 983 18 984 36.
  Definition loc_657 : location_info := LocationInfo file_1 986 8 986 71.
  Definition loc_658 : location_info := LocationInfo file_1 988 8 988 55.
  Definition loc_659 : location_info := LocationInfo file_1 988 55 989 28.
  Definition loc_660 : location_info := LocationInfo file_1 988 8 988 30.
  Definition loc_661 : location_info := LocationInfo file_1 988 8 988 30.
  Definition loc_662 : location_info := LocationInfo file_1 988 31 988 32.
  Definition loc_663 : location_info := LocationInfo file_1 988 31 988 32.
  Definition loc_664 : location_info := LocationInfo file_1 988 34 988 39.
  Definition loc_665 : location_info := LocationInfo file_1 988 34 988 39.
  Definition loc_666 : location_info := LocationInfo file_1 988 41 988 46.
  Definition loc_667 : location_info := LocationInfo file_1 988 41 988 46.
  Definition loc_668 : location_info := LocationInfo file_1 988 48 988 53.
  Definition loc_669 : location_info := LocationInfo file_1 988 48 988 53.
  Definition loc_670 : location_info := LocationInfo file_1 986 23 986 71.
  Definition loc_671 : location_info := LocationInfo file_1 986 25 986 47.
  Definition loc_672 : location_info := LocationInfo file_1 986 48 986 69.
  Definition loc_673 : location_info := LocationInfo file_1 986 48 986 56.
  Definition loc_674 : location_info := LocationInfo file_1 986 49 986 56.
  Definition loc_675 : location_info := LocationInfo file_1 986 49 986 56.
  Definition loc_676 : location_info := LocationInfo file_1 986 50 986 51.
  Definition loc_677 : location_info := LocationInfo file_1 986 50 986 51.
  Definition loc_678 : location_info := LocationInfo file_1 986 59 986 68.
  Definition loc_679 : location_info := LocationInfo file_1 986 59 986 68.
  Definition loc_680 : location_info := LocationInfo file_1 986 60 986 61.
  Definition loc_681 : location_info := LocationInfo file_1 986 60 986 61.
  Definition loc_682 : location_info := LocationInfo file_1 986 25 986 32.
  Definition loc_683 : location_info := LocationInfo file_1 986 26 986 27.
  Definition loc_684 : location_info := LocationInfo file_1 986 26 986 27.
  Definition loc_685 : location_info := LocationInfo file_1 986 35 986 46.
  Definition loc_686 : location_info := LocationInfo file_1 986 35 986 42.
  Definition loc_687 : location_info := LocationInfo file_1 986 35 986 42.
  Definition loc_688 : location_info := LocationInfo file_1 986 36 986 37.
  Definition loc_689 : location_info := LocationInfo file_1 986 36 986 37.
  Definition loc_690 : location_info := LocationInfo file_1 986 45 986 46.
  Definition loc_691 : location_info := LocationInfo file_1 986 8 986 71.
  Definition loc_692 : location_info := LocationInfo file_1 986 12 986 21.
  Definition loc_693 : location_info := LocationInfo file_1 986 12 986 17.
  Definition loc_694 : location_info := LocationInfo file_1 986 12 986 17.
  Definition loc_695 : location_info := LocationInfo file_1 986 20 986 21.
  Definition loc_696 : location_info := LocationInfo file_1 981 8 981 15.
  Definition loc_697 : location_info := LocationInfo file_1 981 9 981 10.
  Definition loc_698 : location_info := LocationInfo file_1 981 9 981 10.
  Definition loc_699 : location_info := LocationInfo file_1 980 20 980 28.
  Definition loc_700 : location_info := LocationInfo file_1 980 20 980 28.
  Definition loc_701 : location_info := LocationInfo file_1 980 21 980 28.
  Definition loc_702 : location_info := LocationInfo file_1 980 21 980 28.
  Definition loc_703 : location_info := LocationInfo file_1 980 22 980 23.
  Definition loc_704 : location_info := LocationInfo file_1 980 22 980 23.
  Definition loc_707 : location_info := LocationInfo file_1 978 8 978 15.
  Definition loc_708 : location_info := LocationInfo file_1 978 9 978 10.
  Definition loc_709 : location_info := LocationInfo file_1 978 9 978 10.
  Definition loc_710 : location_info := LocationInfo file_1 977 20 977 28.
  Definition loc_711 : location_info := LocationInfo file_1 977 20 977 28.
  Definition loc_712 : location_info := LocationInfo file_1 977 21 977 28.
  Definition loc_713 : location_info := LocationInfo file_1 977 21 977 28.
  Definition loc_714 : location_info := LocationInfo file_1 977 22 977 23.
  Definition loc_715 : location_info := LocationInfo file_1 977 22 977 23.
  Definition loc_718 : location_info := LocationInfo file_1 975 8 975 15.
  Definition loc_719 : location_info := LocationInfo file_1 975 9 975 10.
  Definition loc_720 : location_info := LocationInfo file_1 975 9 975 10.
  Definition loc_721 : location_info := LocationInfo file_1 974 20 974 28.
  Definition loc_722 : location_info := LocationInfo file_1 974 20 974 28.
  Definition loc_723 : location_info := LocationInfo file_1 974 21 974 28.
  Definition loc_724 : location_info := LocationInfo file_1 974 21 974 28.
  Definition loc_725 : location_info := LocationInfo file_1 974 22 974 23.
  Definition loc_726 : location_info := LocationInfo file_1 974 22 974 23.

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
        locinfo: loc_123 ;
        LocInfoE loc_139 ("i") <-{ IntOp i32 } LocInfoE loc_140 (i2v 0 i32) ;
        locinfo: loc_124 ;
        Goto "#1"
      ]> $
      <[ "#1" :=
        locinfo: loc_134 ;
        if{IntOp i32, None}: LocInfoE loc_134 ((LocInfoE loc_135 (use{IntOp i32} (LocInfoE loc_136 ("i")))) <{IntOp i32, IntOp i32, i32} (LocInfoE loc_137 (use{IntOp i32} (LocInfoE loc_138 ("nfunc")))))
        then
        locinfo: loc_126 ;
          Goto "#2"
        else
        Goto "#3"
      ]> $
      <[ "#2" :=
        locinfo: loc_126 ;
        expr: (LocInfoE loc_126 (Call (LocInfoE loc_131 (global_rocq_closurecofix_accu)) [@{expr} LocInfoE loc_132 (use{PtrOp} (LocInfoE loc_133 ("s"))) ])) ;
        locinfo: loc_127 ;
        Goto "__cerb_continue0"
      ]> $
      <[ "#3" :=
        Return (VOID)
      ]> $
      <[ "__cerb_continue0" :=
        locinfo: loc_128 ;
        LocInfoE loc_129 ("i") <-{ IntOp i32 }
          LocInfoE loc_128 ((LocInfoE loc_128 (use{IntOp i32} (LocInfoE loc_129 ("i")))) +{IntOp i32, IntOp i32} (LocInfoE loc_128 (i2v 1 i32))) ;
        locinfo: loc_124 ;
        Goto "#1"
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_closurecofix_small]. *)
  Definition impl_rocq_closurecofix_small (global_rocq_alloc_small : loc): function := {|
    f_args := [
      ("s", void*);
      ("p", void*);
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
        locinfo: loc_144 ;
        LocInfoE loc_242 ((LocInfoE loc_243 (!{PtrOp} (LocInfoE loc_244 ("s")))) at{struct_vm_state} "accu") <-{ IntOp i64 }
          LocInfoE loc_245 (Call (LocInfoE loc_247 (global_rocq_alloc_small)) [@{expr} LocInfoE loc_248 (use{PtrOp} (LocInfoE loc_249 ("s"))) ;
          LocInfoE loc_250 (UnOp (CastOp $ IntOp u64) (IntOp i32) (LocInfoE loc_250 (use{IntOp i32} (LocInfoE loc_251 ("size"))))) ;
          LocInfoE loc_252 (UnOp (CastOp $ IntOp u32) (IntOp i32) (LocInfoE loc_252 (i2v 247 i32))) ]) ;
        locinfo: loc_145 ;
        LocInfoE loc_240 ("j") <-{ IntOp i32 } LocInfoE loc_241 (i2v 0 i32) ;
        locinfo: loc_146 ;
        Goto "#1"
      ]> $
      <[ "#1" :=
        locinfo: loc_235 ;
        if{IntOp i32, None}: LocInfoE loc_235 ((LocInfoE loc_236 (use{IntOp i32} (LocInfoE loc_237 ("j")))) <{IntOp i32, IntOp i32, i32} (LocInfoE loc_238 (use{IntOp i32} (LocInfoE loc_239 ("nfunc")))))
        then
        locinfo: loc_209 ;
          Goto "#2"
        else
        locinfo: loc_147 ;
          Goto "#3"
      ]> $
      <[ "#2" :=
        locinfo: loc_209 ;
        LocInfoE loc_218 ((LocInfoE loc_219 (UnOp (CastOp $ PtrOp) (IntOp i64) (LocInfoE loc_220 (use{IntOp i64} (LocInfoE loc_221 ((LocInfoE loc_222 (!{PtrOp} (LocInfoE loc_223 ("s")))) at{struct_vm_state} "accu")))))) at_offset{it_layout i64, PtrOp, IntOp i32} (LocInfoE loc_224 ((LocInfoE loc_225 (use{IntOp i32} (LocInfoE loc_226 ("j")))) +{IntOp i32, IntOp i32} (LocInfoE loc_227 (i2v 2 i32))))) <-{ IntOp i64 }
          LocInfoE loc_228 (use{IntOp i64} (LocInfoE loc_230 ((LocInfoE loc_231 (!{PtrOp} (LocInfoE loc_232 ("p")))) at_offset{it_layout i64, PtrOp, IntOp i32} (LocInfoE loc_233 (use{IntOp i32} (LocInfoE loc_234 ("j"))))))) ;
        locinfo: loc_210 ;
        Goto "__cerb_continue1"
      ]> $
      <[ "#3" :=
        locinfo: loc_147 ;
        LocInfoE loc_191 ((LocInfoE loc_192 (UnOp (CastOp $ PtrOp) (IntOp i64) (LocInfoE loc_193 (use{IntOp i64} (LocInfoE loc_194 ((LocInfoE loc_195 (!{PtrOp} (LocInfoE loc_196 ("s")))) at{struct_vm_state} "accu")))))) at_offset{it_layout i64, PtrOp, IntOp i32} (LocInfoE loc_197 ((LocInfoE loc_198 (use{IntOp i32} (LocInfoE loc_199 ("size")))) -{IntOp i32, IntOp i32} (LocInfoE loc_200 (i2v 1 i32))))) <-{ IntOp i64 }
          LocInfoE loc_201 (use{IntOp i64} (LocInfoE loc_203 ((LocInfoE loc_204 (!{PtrOp} (LocInfoE loc_205 ("p")))) at_offset{it_layout i64, PtrOp, IntOp i32} (LocInfoE loc_206 (use{IntOp i32} (LocInfoE loc_207 ("nfunc"))))))) ;
        locinfo: loc_148 ;
        LocInfoE loc_185 ("j") <-{ IntOp i32 }
          LocInfoE loc_186 ((LocInfoE loc_187 (use{IntOp i32} (LocInfoE loc_188 ("nfunc")))) +{IntOp i32, IntOp i32} (LocInfoE loc_189 (i2v 1 i32))) ;
        locinfo: loc_149 ;
        Goto "#4"
      ]> $
      <[ "#4" :=
        locinfo: loc_177 ;
        if{IntOp i32, None}: LocInfoE loc_177 ((LocInfoE loc_178 (use{IntOp i32} (LocInfoE loc_179 ("j")))) ≤{IntOp i32, IntOp i32, i32} (LocInfoE loc_180 ((LocInfoE loc_181 (use{IntOp i32} (LocInfoE loc_182 ("nfunc")))) +{IntOp i32, IntOp i32} (LocInfoE loc_183 (use{IntOp i32} (LocInfoE loc_184 ("nvars")))))))
        then
        locinfo: loc_151 ;
          Goto "#5"
        else
        Goto "#6"
      ]> $
      <[ "#5" :=
        locinfo: loc_151 ;
        LocInfoE loc_160 ((LocInfoE loc_161 (UnOp (CastOp $ PtrOp) (IntOp i64) (LocInfoE loc_162 (use{IntOp i64} (LocInfoE loc_163 ((LocInfoE loc_164 (!{PtrOp} (LocInfoE loc_165 ("s")))) at{struct_vm_state} "accu")))))) at_offset{it_layout i64, PtrOp, IntOp i32} (LocInfoE loc_166 ((LocInfoE loc_167 (use{IntOp i32} (LocInfoE loc_168 ("j")))) +{IntOp i32, IntOp i32} (LocInfoE loc_169 (i2v 1 i32))))) <-{ IntOp i64 }
          LocInfoE loc_170 (use{IntOp i64} (LocInfoE loc_172 ((LocInfoE loc_173 (!{PtrOp} (LocInfoE loc_174 ("p")))) at_offset{it_layout i64, PtrOp, IntOp i32} (LocInfoE loc_175 (use{IntOp i32} (LocInfoE loc_176 ("j"))))))) ;
        locinfo: loc_152 ;
        Goto "__cerb_continue2"
      ]> $
      <[ "#6" :=
        Return (VOID)
      ]> $
      <[ "__cerb_continue1" :=
        locinfo: loc_211 ;
        LocInfoE loc_212 ("j") <-{ IntOp i32 }
          LocInfoE loc_213 ((LocInfoE loc_214 (use{IntOp i32} (LocInfoE loc_215 ("j")))) +{IntOp i32, IntOp i32} (i2v 1 i32)) ;
        locinfo: loc_146 ;
        Goto "#1"
      ]> $
      <[ "__cerb_continue2" :=
        locinfo: loc_153 ;
        LocInfoE loc_154 ("j") <-{ IntOp i32 }
          LocInfoE loc_155 ((LocInfoE loc_156 (use{IntOp i32} (LocInfoE loc_157 ("j")))) +{IntOp i32, IntOp i32} (i2v 1 i32)) ;
        locinfo: loc_149 ;
        Goto "#4"
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_closurecofix_shr]. *)
  Definition impl_rocq_closurecofix_shr (global_caml_alloc_shr global_caml_initialize : loc): function := {|
    f_args := [
      ("s", void*);
      ("p", void*);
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
        locinfo: loc_256 ;
        LocInfoE loc_363 ((LocInfoE loc_364 (!{PtrOp} (LocInfoE loc_365 ("s")))) at{struct_vm_state} "accu") <-{ IntOp i64 }
          LocInfoE loc_366 (Call (LocInfoE loc_368 (global_caml_alloc_shr)) [@{expr} LocInfoE loc_369 (UnOp (CastOp $ IntOp u64) (IntOp i32) (LocInfoE loc_369 (use{IntOp i32} (LocInfoE loc_370 ("size"))))) ;
          LocInfoE loc_371 (UnOp (CastOp $ IntOp u32) (IntOp i32) (LocInfoE loc_371 (i2v 247 i32))) ]) ;
        locinfo: loc_257 ;
        LocInfoE loc_361 ("j") <-{ IntOp i32 } LocInfoE loc_362 (i2v 0 i32) ;
        locinfo: loc_258 ;
        Goto "#1"
      ]> $
      <[ "#1" :=
        locinfo: loc_356 ;
        if{IntOp i32, None}: LocInfoE loc_356 ((LocInfoE loc_357 (use{IntOp i32} (LocInfoE loc_358 ("j")))) <{IntOp i32, IntOp i32, i32} (LocInfoE loc_359 (use{IntOp i32} (LocInfoE loc_360 ("nfunc")))))
        then
        locinfo: loc_327 ;
          Goto "#2"
        else
        locinfo: loc_259 ;
          Goto "#3"
      ]> $
      <[ "#2" :=
        locinfo: loc_327 ;
        expr: (LocInfoE loc_327 (Call (LocInfoE loc_336 (global_caml_initialize)) [@{expr} LocInfoE loc_337 (&(LocInfoE loc_339 ((LocInfoE loc_340 (UnOp (CastOp $ PtrOp) (IntOp i64) (LocInfoE loc_341 (use{IntOp i64} (LocInfoE loc_342 ((LocInfoE loc_343 (!{PtrOp} (LocInfoE loc_344 ("s")))) at{struct_vm_state} "accu")))))) at_offset{it_layout i64, PtrOp, IntOp i32} (LocInfoE loc_345 ((LocInfoE loc_346 (use{IntOp i32} (LocInfoE loc_347 ("j")))) +{IntOp i32, IntOp i32} (LocInfoE loc_348 (i2v 2 i32))))))) ;
        LocInfoE loc_349 (use{IntOp i64} (LocInfoE loc_351 ((LocInfoE loc_352 (!{PtrOp} (LocInfoE loc_353 ("p")))) at_offset{it_layout i64, PtrOp, IntOp i32} (LocInfoE loc_354 (use{IntOp i32} (LocInfoE loc_355 ("j"))))))) ])) ;
        locinfo: loc_328 ;
        Goto "__cerb_continue3"
      ]> $
      <[ "#3" :=
        locinfo: loc_259 ;
        expr: (LocInfoE loc_259 (Call (LocInfoE loc_306 (global_caml_initialize)) [@{expr} LocInfoE loc_307 (&(LocInfoE loc_309 ((LocInfoE loc_310 (UnOp (CastOp $ PtrOp) (IntOp i64) (LocInfoE loc_311 (use{IntOp i64} (LocInfoE loc_312 ((LocInfoE loc_313 (!{PtrOp} (LocInfoE loc_314 ("s")))) at{struct_vm_state} "accu")))))) at_offset{it_layout i64, PtrOp, IntOp i32} (LocInfoE loc_315 ((LocInfoE loc_316 (use{IntOp i32} (LocInfoE loc_317 ("size")))) -{IntOp i32, IntOp i32} (LocInfoE loc_318 (i2v 1 i32))))))) ;
        LocInfoE loc_319 (use{IntOp i64} (LocInfoE loc_321 ((LocInfoE loc_322 (!{PtrOp} (LocInfoE loc_323 ("p")))) at_offset{it_layout i64, PtrOp, IntOp i32} (LocInfoE loc_324 (use{IntOp i32} (LocInfoE loc_325 ("nfunc"))))))) ])) ;
        locinfo: loc_260 ;
        LocInfoE loc_300 ("j") <-{ IntOp i32 }
          LocInfoE loc_301 ((LocInfoE loc_302 (use{IntOp i32} (LocInfoE loc_303 ("nfunc")))) +{IntOp i32, IntOp i32} (LocInfoE loc_304 (i2v 1 i32))) ;
        locinfo: loc_261 ;
        Goto "#4"
      ]> $
      <[ "#4" :=
        locinfo: loc_292 ;
        if{IntOp i32, None}: LocInfoE loc_292 ((LocInfoE loc_293 (use{IntOp i32} (LocInfoE loc_294 ("j")))) ≤{IntOp i32, IntOp i32, i32} (LocInfoE loc_295 ((LocInfoE loc_296 (use{IntOp i32} (LocInfoE loc_297 ("nfunc")))) +{IntOp i32, IntOp i32} (LocInfoE loc_298 (use{IntOp i32} (LocInfoE loc_299 ("nvars")))))))
        then
        locinfo: loc_263 ;
          Goto "#5"
        else
        Goto "#6"
      ]> $
      <[ "#5" :=
        locinfo: loc_263 ;
        expr: (LocInfoE loc_263 (Call (LocInfoE loc_272 (global_caml_initialize)) [@{expr} LocInfoE loc_273 (&(LocInfoE loc_275 ((LocInfoE loc_276 (UnOp (CastOp $ PtrOp) (IntOp i64) (LocInfoE loc_277 (use{IntOp i64} (LocInfoE loc_278 ((LocInfoE loc_279 (!{PtrOp} (LocInfoE loc_280 ("s")))) at{struct_vm_state} "accu")))))) at_offset{it_layout i64, PtrOp, IntOp i32} (LocInfoE loc_281 ((LocInfoE loc_282 (use{IntOp i32} (LocInfoE loc_283 ("j")))) +{IntOp i32, IntOp i32} (LocInfoE loc_284 (i2v 1 i32))))))) ;
        LocInfoE loc_285 (use{IntOp i64} (LocInfoE loc_287 ((LocInfoE loc_288 (!{PtrOp} (LocInfoE loc_289 ("p")))) at_offset{it_layout i64, PtrOp, IntOp i32} (LocInfoE loc_290 (use{IntOp i32} (LocInfoE loc_291 ("j"))))))) ])) ;
        locinfo: loc_264 ;
        Goto "__cerb_continue4"
      ]> $
      <[ "#6" :=
        Return (VOID)
      ]> $
      <[ "__cerb_continue3" :=
        locinfo: loc_329 ;
        LocInfoE loc_330 ("j") <-{ IntOp i32 }
          LocInfoE loc_331 ((LocInfoE loc_332 (use{IntOp i32} (LocInfoE loc_333 ("j")))) +{IntOp i32, IntOp i32} (i2v 1 i32)) ;
        locinfo: loc_258 ;
        Goto "#1"
      ]> $
      <[ "__cerb_continue4" :=
        locinfo: loc_265 ;
        LocInfoE loc_266 ("j") <-{ IntOp i32 }
          LocInfoE loc_267 ((LocInfoE loc_268 (use{IntOp i32} (LocInfoE loc_269 ("j")))) +{IntOp i32, IntOp i32} (i2v 1 i32)) ;
        locinfo: loc_261 ;
        Goto "#4"
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_closurecofix_clos]. *)
  Definition impl_rocq_closurecofix_clos (global_rocq_closurecofix_shr global_rocq_closurecofix_small : loc): function := {|
    f_args := [
      ("s", void*);
      ("p", void*);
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
        locinfo: loc_443 ;
        if{IntOp i32, Some "#1"}: LocInfoE loc_443 ((LocInfoE loc_444 (use{IntOp i32} (LocInfoE loc_445 ("size")))) ≤{IntOp i32, IntOp i32, i32} (LocInfoE loc_446 (i2v 256 i32)))
        then
        locinfo: loc_416 ;
          Goto "#2"
        else
        locinfo: loc_430 ;
          Goto "#3"
      ]> $
      <[ "#1" :=
        locinfo: loc_375 ;
        LocInfoE loc_393 ((LocInfoE loc_394 (UnOp (CastOp $ PtrOp) (IntOp i64) (LocInfoE loc_395 (use{IntOp i64} (LocInfoE loc_396 ((LocInfoE loc_397 (!{PtrOp} (LocInfoE loc_398 ("s")))) at{struct_vm_state} "accu")))))) at_offset{it_layout i64, PtrOp, IntOp i32} (LocInfoE loc_399 (i2v 0 i32))) <-{ IntOp i64 }
          LocInfoE loc_400 (UnOp (CastOp $ IntOp i64) (PtrOp) (LocInfoE loc_401 ((LocInfoE loc_402 (use{PtrOp} (LocInfoE loc_403 ((LocInfoE loc_404 (!{PtrOp} (LocInfoE loc_405 ("s")))) at{struct_vm_state} "pc")))) at_offset{it_layout i32, PtrOp, IntOp i32} (LocInfoE loc_406 (use{IntOp i32} (LocInfoE loc_408 ((LocInfoE loc_409 (!{PtrOp} (LocInfoE loc_410 ((LocInfoE loc_411 (!{PtrOp} (LocInfoE loc_412 ("s")))) at{struct_vm_state} "pc")))) at_offset{it_layout i32, PtrOp, IntOp i32} (LocInfoE loc_413 (use{IntOp i32} (LocInfoE loc_414 ("i"))))))))))) ;
        locinfo: loc_376 ;
        LocInfoE loc_378 ((LocInfoE loc_379 (UnOp (CastOp $ PtrOp) (IntOp i64) (LocInfoE loc_380 (use{IntOp i64} (LocInfoE loc_381 ((LocInfoE loc_382 (!{PtrOp} (LocInfoE loc_383 ("s")))) at{struct_vm_state} "accu")))))) at_offset{it_layout i64, PtrOp, IntOp i32} (LocInfoE loc_384 (i2v 1 i32))) <-{ IntOp i64 }
          LocInfoE loc_385 ((LocInfoE loc_386 (UnOp (CastOp $ IntOp i64) (IntOp u64) (LocInfoE loc_387 ((LocInfoE loc_388 (UnOp (CastOp $ IntOp u64) (IntOp i32) (LocInfoE loc_389 (i2v 2 i32)))) <<{IntOp u64, IntOp u64} (LocInfoE loc_390 (UnOp (CastOp $ IntOp u64) (IntOp i32) (LocInfoE loc_390 (i2v 1 i32)))))))) +{IntOp i64, IntOp i64} (LocInfoE loc_391 (UnOp (CastOp $ IntOp i64) (IntOp i32) (LocInfoE loc_391 (i2v 1 i32))))) ;
        Return (VOID)
      ]> $
      <[ "#2" :=
        locinfo: loc_416 ;
        expr: (LocInfoE loc_416 (Call (LocInfoE loc_418 (global_rocq_closurecofix_small)) [@{expr} LocInfoE loc_419 (use{PtrOp} (LocInfoE loc_420 ("s"))) ;
        LocInfoE loc_421 (use{PtrOp} (LocInfoE loc_422 ("p"))) ;
        LocInfoE loc_423 (use{IntOp i32} (LocInfoE loc_424 ("nfunc"))) ;
        LocInfoE loc_425 (use{IntOp i32} (LocInfoE loc_426 ("nvars"))) ;
        LocInfoE loc_427 (use{IntOp i32} (LocInfoE loc_428 ("size"))) ])) ;
        locinfo: loc_375 ;
        Goto "#1"
      ]> $
      <[ "#3" :=
        locinfo: loc_430 ;
        expr: (LocInfoE loc_430 (Call (LocInfoE loc_432 (global_rocq_closurecofix_shr)) [@{expr} LocInfoE loc_433 (use{PtrOp} (LocInfoE loc_434 ("s"))) ;
        LocInfoE loc_435 (use{PtrOp} (LocInfoE loc_436 ("p"))) ;
        LocInfoE loc_437 (use{IntOp i32} (LocInfoE loc_438 ("nfunc"))) ;
        LocInfoE loc_439 (use{IntOp i32} (LocInfoE loc_440 ("nvars"))) ;
        LocInfoE loc_441 (use{IntOp i32} (LocInfoE loc_442 ("size"))) ])) ;
        locinfo: loc_375 ;
        Goto "#1"
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_closurecofix_fun]. *)
  Definition impl_rocq_closurecofix_fun (global_caml_modify global_rocq_alloc_small global_rocq_closurecofix_clos : loc): function := {|
    f_args := [
      ("s", void*);
      ("p", void*);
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
        locinfo: loc_450 ;
        expr: (LocInfoE loc_450 (Call (LocInfoE loc_489 (global_rocq_closurecofix_clos)) [@{expr} LocInfoE loc_490 (use{PtrOp} (LocInfoE loc_491 ("s"))) ;
        LocInfoE loc_492 (use{PtrOp} (LocInfoE loc_493 ("p"))) ;
        LocInfoE loc_494 (use{IntOp i32} (LocInfoE loc_495 ("nfunc"))) ;
        LocInfoE loc_496 (use{IntOp i32} (LocInfoE loc_497 ("nvars"))) ;
        LocInfoE loc_498 (use{IntOp i32} (LocInfoE loc_499 ("size"))) ;
        LocInfoE loc_500 (use{IntOp i32} (LocInfoE loc_501 ("i"))) ])) ;
        locinfo: loc_451 ;
        LocInfoE loc_480 ("block") <-{ IntOp i64 }
          LocInfoE loc_481 (Call (LocInfoE loc_483 (global_rocq_alloc_small)) [@{expr} LocInfoE loc_484 (use{PtrOp} (LocInfoE loc_485 ("s"))) ;
          LocInfoE loc_486 (UnOp (CastOp $ IntOp u64) (IntOp i32) (LocInfoE loc_486 (i2v 1 i32))) ;
          LocInfoE loc_487 (UnOp (CastOp $ IntOp u32) (IntOp i32) (LocInfoE loc_487 (i2v 6 i32))) ]) ;
        locinfo: loc_452 ;
        LocInfoE loc_471 ((LocInfoE loc_472 (UnOp (CastOp $ PtrOp) (IntOp i64) (LocInfoE loc_473 (use{IntOp i64} (LocInfoE loc_474 ("block")))))) at_offset{it_layout i64, PtrOp, IntOp i32} (LocInfoE loc_475 (i2v 0 i32))) <-{ IntOp i64 }
          LocInfoE loc_476 (use{IntOp i64} (LocInfoE loc_477 ((LocInfoE loc_478 (!{PtrOp} (LocInfoE loc_479 ("s")))) at{struct_vm_state} "accu"))) ;
        locinfo: loc_453 ;
        expr: (LocInfoE loc_453 (Call (LocInfoE loc_455 (global_caml_modify)) [@{expr} LocInfoE loc_456 (&(LocInfoE loc_458 ((LocInfoE loc_459 (UnOp (CastOp $ PtrOp) (IntOp i64) (LocInfoE loc_460 (use{IntOp i64} (LocInfoE loc_462 ((LocInfoE loc_463 (!{PtrOp} (LocInfoE loc_464 ("p")))) at_offset{it_layout i64, PtrOp, IntOp i32} (LocInfoE loc_465 (use{IntOp i32} (LocInfoE loc_466 ("i")))))))))) at_offset{it_layout i64, PtrOp, IntOp i32} (LocInfoE loc_467 (i2v 2 i32))))) ;
        LocInfoE loc_468 (use{IntOp i64} (LocInfoE loc_469 ("block"))) ])) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_closurecofix_funs]. *)
  Definition impl_rocq_closurecofix_funs (global_rocq_closurecofix_fun : loc): function := {|
    f_args := [
      ("s", void*);
      ("p", void*);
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
        locinfo: loc_505 ;
        LocInfoE loc_531 ("i") <-{ IntOp i32 } LocInfoE loc_532 (i2v 0 i32) ;
        locinfo: loc_506 ;
        Goto "#1"
      ]> $
      <[ "#1" :=
        locinfo: loc_526 ;
        if{IntOp i32, None}: LocInfoE loc_526 ((LocInfoE loc_527 (use{IntOp i32} (LocInfoE loc_528 ("i")))) <{IntOp i32, IntOp i32, i32} (LocInfoE loc_529 (use{IntOp i32} (LocInfoE loc_530 ("nfunc")))))
        then
        locinfo: loc_508 ;
          Goto "#2"
        else
        Goto "#3"
      ]> $
      <[ "#2" :=
        locinfo: loc_508 ;
        expr: (LocInfoE loc_508 (Call (LocInfoE loc_513 (global_rocq_closurecofix_fun)) [@{expr} LocInfoE loc_514 (use{PtrOp} (LocInfoE loc_515 ("s"))) ;
        LocInfoE loc_516 (use{PtrOp} (LocInfoE loc_517 ("p"))) ;
        LocInfoE loc_518 (use{IntOp i32} (LocInfoE loc_519 ("nfunc"))) ;
        LocInfoE loc_520 (use{IntOp i32} (LocInfoE loc_521 ("nvars"))) ;
        LocInfoE loc_522 (use{IntOp i32} (LocInfoE loc_523 ("size"))) ;
        LocInfoE loc_524 (use{IntOp i32} (LocInfoE loc_525 ("i"))) ])) ;
        locinfo: loc_509 ;
        Goto "__cerb_continue5"
      ]> $
      <[ "#3" :=
        Return (VOID)
      ]> $
      <[ "__cerb_continue5" :=
        locinfo: loc_510 ;
        LocInfoE loc_511 ("i") <-{ IntOp i32 }
          LocInfoE loc_510 ((LocInfoE loc_510 (use{IntOp i32} (LocInfoE loc_511 ("i")))) +{IntOp i32, IntOp i32} (LocInfoE loc_510 (i2v 1 i32))) ;
        locinfo: loc_506 ;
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
        locinfo: loc_537 ;
        expr: (LocInfoE loc_537 (Call (LocInfoE loc_641 (global_rocq_closurerec_types)) [@{expr} LocInfoE loc_642 (use{PtrOp} (LocInfoE loc_643 ("s"))) ;
        LocInfoE loc_644 (use{IntOp i32} (LocInfoE loc_645 ("nfunc"))) ])) ;
        locinfo: loc_538 ;
        LocInfoE loc_630 ((LocInfoE loc_631 (!{PtrOp} (LocInfoE loc_632 ("s")))) at{struct_vm_state} "pc") <-{ PtrOp }
          LocInfoE loc_633 ((LocInfoE loc_634 (use{PtrOp} (LocInfoE loc_635 ((LocInfoE loc_636 (!{PtrOp} (LocInfoE loc_637 ("s")))) at{struct_vm_state} "pc")))) at_offset{it_layout i32, PtrOp, IntOp i32} (LocInfoE loc_638 (use{IntOp i32} (LocInfoE loc_639 ("nfunc"))))) ;
        locinfo: loc_539 ;
        LocInfoE loc_621 ((LocInfoE loc_622 (!{PtrOp} (LocInfoE loc_623 ("s")))) at{struct_vm_state} "sp") <-{ PtrOp }
          LocInfoE loc_624 ((LocInfoE loc_625 (use{PtrOp} (LocInfoE loc_626 ((LocInfoE loc_627 (!{PtrOp} (LocInfoE loc_628 ("s")))) at{struct_vm_state} "sp")))) at_neg_offset{it_layout i64, PtrOp, IntOp i32} (LocInfoE loc_629 (i2v 1 i32))) ;
        locinfo: loc_540 ;
        LocInfoE loc_613 (!{PtrOp} (LocInfoE loc_614 ((LocInfoE loc_615 (!{PtrOp} (LocInfoE loc_616 ("s")))) at{struct_vm_state} "sp"))) <-{ IntOp i64 }
          LocInfoE loc_617 (use{IntOp i64} (LocInfoE loc_618 ((LocInfoE loc_619 (!{PtrOp} (LocInfoE loc_620 ("s")))) at{struct_vm_state} "accu"))) ;
        locinfo: loc_541 ;
        expr: (LocInfoE loc_541 (Call (LocInfoE loc_607 (global_rocq_closurecofix_accus)) [@{expr} LocInfoE loc_608 (use{PtrOp} (LocInfoE loc_609 ("s"))) ;
        LocInfoE loc_610 (use{IntOp i32} (LocInfoE loc_611 ("nfunc"))) ])) ;
        locinfo: loc_542 ;
        LocInfoE loc_601 ("p") <-{ PtrOp }
          LocInfoE loc_602 (use{PtrOp} (LocInfoE loc_603 ((LocInfoE loc_604 (!{PtrOp} (LocInfoE loc_605 ("s")))) at{struct_vm_state} "sp"))) ;
        locinfo: loc_543 ;
        LocInfoE loc_593 ("size") <-{ IntOp i32 }
          LocInfoE loc_594 ((LocInfoE loc_595 ((LocInfoE loc_596 (use{IntOp i32} (LocInfoE loc_597 ("nfunc")))) +{IntOp i32, IntOp i32} (LocInfoE loc_598 (use{IntOp i32} (LocInfoE loc_599 ("nvars")))))) +{IntOp i32, IntOp i32} (LocInfoE loc_600 (i2v 3 i32))) ;
        locinfo: loc_544 ;
        expr: (LocInfoE loc_544 (Call (LocInfoE loc_582 (global_rocq_closurecofix_funs)) [@{expr} LocInfoE loc_583 (use{PtrOp} (LocInfoE loc_584 ("s"))) ;
        LocInfoE loc_585 (use{PtrOp} (LocInfoE loc_586 ("p"))) ;
        LocInfoE loc_587 (use{IntOp i32} (LocInfoE loc_588 ("nfunc"))) ;
        LocInfoE loc_589 (use{IntOp i32} (LocInfoE loc_590 ("nvars"))) ;
        LocInfoE loc_591 (use{IntOp i32} (LocInfoE loc_592 ("size"))) ])) ;
        locinfo: loc_545 ;
        LocInfoE loc_571 ((LocInfoE loc_572 (!{PtrOp} (LocInfoE loc_573 ("s")))) at{struct_vm_state} "pc") <-{ PtrOp }
          LocInfoE loc_574 ((LocInfoE loc_575 (use{PtrOp} (LocInfoE loc_576 ((LocInfoE loc_577 (!{PtrOp} (LocInfoE loc_578 ("s")))) at{struct_vm_state} "pc")))) at_offset{it_layout i32, PtrOp, IntOp i32} (LocInfoE loc_579 (use{IntOp i32} (LocInfoE loc_580 ("nfunc"))))) ;
        locinfo: loc_546 ;
        LocInfoE loc_561 ((LocInfoE loc_562 (!{PtrOp} (LocInfoE loc_563 ("s")))) at{struct_vm_state} "accu") <-{ IntOp i64 }
          LocInfoE loc_564 (use{IntOp i64} (LocInfoE loc_566 ((LocInfoE loc_567 (!{PtrOp} (LocInfoE loc_568 ("p")))) at_offset{it_layout i64, PtrOp, IntOp i32} (LocInfoE loc_569 (use{IntOp i32} (LocInfoE loc_570 ("start"))))))) ;
        locinfo: loc_547 ;
        LocInfoE loc_548 ((LocInfoE loc_549 (!{PtrOp} (LocInfoE loc_550 ("s")))) at{struct_vm_state} "sp") <-{ PtrOp }
          LocInfoE loc_551 ((LocInfoE loc_552 ((LocInfoE loc_553 ((LocInfoE loc_554 (use{PtrOp} (LocInfoE loc_555 ("p")))) at_offset{it_layout i64, PtrOp, IntOp i32} (LocInfoE loc_556 (use{IntOp i32} (LocInfoE loc_557 ("nfunc")))))) at_offset{it_layout i64, PtrOp, IntOp i32} (LocInfoE loc_558 (i2v 1 i32)))) at_offset{it_layout i64, PtrOp, IntOp i32} (LocInfoE loc_559 (use{IntOp i32} (LocInfoE loc_560 ("nvars"))))) ;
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
          LocInfoE loc_721 (use{IntOp i32} (LocInfoE loc_723 (!{PtrOp} (LocInfoE loc_724 ((LocInfoE loc_725 (!{PtrOp} (LocInfoE loc_726 ("s")))) at{struct_vm_state} "pc"))))) ;
        locinfo: loc_649 ;
        LocInfoE loc_718 ((LocInfoE loc_719 (!{PtrOp} (LocInfoE loc_720 ("s")))) at{struct_vm_state} "pc") <-{ PtrOp }
          LocInfoE loc_649 ((LocInfoE loc_649 (use{PtrOp} (LocInfoE loc_718 ((LocInfoE loc_719 (!{PtrOp} (LocInfoE loc_720 ("s")))) at{struct_vm_state} "pc")))) at_offset{it_layout i32, PtrOp, IntOp i32} (LocInfoE loc_649 (i2v 1 i32))) ;
        "nvars" <-{ IntOp i32 }
          LocInfoE loc_710 (use{IntOp i32} (LocInfoE loc_712 (!{PtrOp} (LocInfoE loc_713 ((LocInfoE loc_714 (!{PtrOp} (LocInfoE loc_715 ("s")))) at{struct_vm_state} "pc"))))) ;
        locinfo: loc_651 ;
        LocInfoE loc_707 ((LocInfoE loc_708 (!{PtrOp} (LocInfoE loc_709 ("s")))) at{struct_vm_state} "pc") <-{ PtrOp }
          LocInfoE loc_651 ((LocInfoE loc_651 (use{PtrOp} (LocInfoE loc_707 ((LocInfoE loc_708 (!{PtrOp} (LocInfoE loc_709 ("s")))) at{struct_vm_state} "pc")))) at_offset{it_layout i32, PtrOp, IntOp i32} (LocInfoE loc_651 (i2v 1 i32))) ;
        "start" <-{ IntOp i32 }
          LocInfoE loc_699 (use{IntOp i32} (LocInfoE loc_701 (!{PtrOp} (LocInfoE loc_702 ((LocInfoE loc_703 (!{PtrOp} (LocInfoE loc_704 ("s")))) at{struct_vm_state} "pc"))))) ;
        locinfo: loc_653 ;
        LocInfoE loc_696 ((LocInfoE loc_697 (!{PtrOp} (LocInfoE loc_698 ("s")))) at{struct_vm_state} "pc") <-{ PtrOp }
          LocInfoE loc_653 ((LocInfoE loc_653 (use{PtrOp} (LocInfoE loc_696 ((LocInfoE loc_697 (!{PtrOp} (LocInfoE loc_698 ("s")))) at{struct_vm_state} "pc")))) at_offset{it_layout i32, PtrOp, IntOp i32} (LocInfoE loc_653 (i2v 1 i32))) ;
        locinfo: loc_692 ;
        if{IntOp i32, Some "#1"}: LocInfoE loc_692 ((LocInfoE loc_693 (use{IntOp i32} (LocInfoE loc_694 ("nvars")))) >{IntOp i32, IntOp i32, i32} (LocInfoE loc_695 (i2v 0 i32)))
        then
        locinfo: loc_671 ;
          Goto "#2"
        else
        locinfo: loc_658 ;
          Goto "#3"
      ]> $
      <[ "#1" :=
        locinfo: loc_658 ;
        expr: (LocInfoE loc_658 (Call (LocInfoE loc_661 (global_rocq_closurecofix_rest)) [@{expr} LocInfoE loc_662 (use{PtrOp} (LocInfoE loc_663 ("s"))) ;
        LocInfoE loc_664 (use{IntOp i32} (LocInfoE loc_665 ("nfunc"))) ;
        LocInfoE loc_666 (use{IntOp i32} (LocInfoE loc_667 ("nvars"))) ;
        LocInfoE loc_668 (use{IntOp i32} (LocInfoE loc_669 ("start"))) ])) ;
        Return (VOID)
      ]> $
      <[ "#2" :=
        locinfo: loc_671 ;
        LocInfoE loc_682 ((LocInfoE loc_683 (!{PtrOp} (LocInfoE loc_684 ("s")))) at{struct_vm_state} "sp") <-{ PtrOp }
          LocInfoE loc_685 ((LocInfoE loc_686 (use{PtrOp} (LocInfoE loc_687 ((LocInfoE loc_688 (!{PtrOp} (LocInfoE loc_689 ("s")))) at{struct_vm_state} "sp")))) at_neg_offset{it_layout i64, PtrOp, IntOp i32} (LocInfoE loc_690 (i2v 1 i32))) ;
        locinfo: loc_672 ;
        LocInfoE loc_674 (!{PtrOp} (LocInfoE loc_675 ((LocInfoE loc_676 (!{PtrOp} (LocInfoE loc_677 ("s")))) at{struct_vm_state} "sp"))) <-{ IntOp i64 }
          LocInfoE loc_678 (use{IntOp i64} (LocInfoE loc_679 ((LocInfoE loc_680 (!{PtrOp} (LocInfoE loc_681 ("s")))) at{struct_vm_state} "accu"))) ;
        locinfo: loc_658 ;
        Goto "#1"
      ]> $
      <[ "#3" :=
        locinfo: loc_658 ;
        Goto "#1"
      ]> $∅
    )%E
  |}.
End code.
