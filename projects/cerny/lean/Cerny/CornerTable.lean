module

public import Cerny.Corner

/-!
# Interval Verification for Small Defect Rates

Each row of four stores defect endpoints, k, intermediate time T, and two iteration counts.
three needs only k and one iteration count. Times and fractions are scaled in units of 10⁻⁶.
-/

@[expose] public section

namespace CernyBudget.Corner

set_option maxHeartbeats 5000000 in
theorem first : Range (First (13/40) (21/20) (7/20000)) 0 20000 :=
  join
    (join
      (join
        (join
          (join
            (four (13/40) (21/20) (7/20000) 0 1250 38982 392 2160 14472 3 31 (by decide +kernel))
            (join
              (four (13/40) (21/20) (7/20000) 1250 2500 57429 797 952 5174 3 21 (by decide +kernel))
              (four (13/40) (21/20) (7/20000) 2500 3125 65210 1001 729 3723 3 19 (by decide +kernel))))
          (join
            (four (13/40) (21/20) (7/20000) 3125 3750 72410 1206 586 2846 3 17 (by decide +kernel))
            (join
              (four (13/40) (21/20) (7/20000) 3750 4375 79152 1411 486 2271 3 16 (by decide +kernel))
              (four (13/40) (21/20) (7/20000) 4375 5000 85564 1616 414 1868 3 15 (by decide +kernel)))))
        (join
          (join
            (four (13/40) (21/20) (7/20000) 5000 5312 88666 1718 384 1711 3 15 (by decide +kernel))
            (join
              (four (13/40) (21/20) (7/20000) 5312 5625 91692 1821 359 1573 3 14 (by decide +kernel))
              (four (13/40) (21/20) (7/20000) 5625 5937 94656 1924 336 1454 3 14 (by decide +kernel))))
          (join
            (four (13/40) (21/20) (7/20000) 5937 6250 97579 2026 315 1351 3 13 (by decide +kernel))
            (join
              (four (13/40) (21/20) (7/20000) 6250 6562 100419 2129 297 1258 3 13 (by decide +kernel))
              (four (13/40) (21/20) (7/20000) 6562 6875 103247 2232 281 1175 3 13 (by decide +kernel))))))
      (join
        (join
          (join
            (four (13/40) (21/20) (7/20000) 6875 7187 106033 2333 266 1103 3 12 (by decide +kernel))
            (join
              (four (13/40) (21/20) (7/20000) 7187 7500 108734 2437 252 1037 3 12 (by decide +kernel))
              (four (13/40) (21/20) (7/20000) 7500 7656 110079 2488 246 1006 3 12 (by decide +kernel))))
          (join
            (four (13/40) (21/20) (7/20000) 7656 7812 111421 2539 240 978 3 12 (by decide +kernel))
            (join
              (four (13/40) (21/20) (7/20000) 7812 7968 112708 2592 234 950 2 13 (by decide +kernel))
              (four (13/40) (21/20) (7/20000) 7968 8125 114010 2645 228 924 2 13 (by decide +kernel)))))
        (join
          (join
            (four (13/40) (21/20) (7/20000) 8125 8281 115289 2697 223 898 2 13 (by decide +kernel))
            (join
              (four (13/40) (21/20) (7/20000) 8281 8437 116555 2749 218 874 2 12 (by decide +kernel))
              (four (13/40) (21/20) (7/20000) 8437 8593 117781 2803 213 851 2 12 (by decide +kernel))))
          (join
            (four (13/40) (21/20) (7/20000) 8593 8750 119027 2857 208 829 2 12 (by decide +kernel))
            (join
              (four (13/40) (21/20) (7/20000) 8750 8906 120251 2910 203 808 2 12 (by decide +kernel))
              (four (13/40) (21/20) (7/20000) 8906 9062 121475 2963 199 787 2 12 (by decide +kernel)))))))
    (join
      (join
        (join
          (join
            (four (13/40) (21/20) (7/20000) 9062 9218 122700 3016 195 768 2 12 (by decide +kernel))
            (join
              (four (13/40) (21/20) (7/20000) 9218 9375 123926 3069 191 749 2 12 (by decide +kernel))
              (four (13/40) (21/20) (7/20000) 9375 9531 125130 3121 187 732 2 12 (by decide +kernel))))
          (join
            (four (13/40) (21/20) (7/20000) 9531 9687 126351 3173 183 715 2 12 (by decide +kernel))
            (join
              (four (13/40) (21/20) (7/20000) 9687 10000 128715 3280 176 683 2 11 (by decide +kernel))
              (four (13/40) (21/20) (7/20000) 10000 10312 131039 3387 169 653 2 11 (by decide +kernel)))))
        (join
          (join
            (four (13/40) (21/20) (7/20000) 10312 10625 133355 3494 163 625 2 11 (by decide +kernel))
            (join
              (four (13/40) (21/20) (7/20000) 10625 10937 135656 3600 157 599 2 11 (by decide +kernel))
              (four (13/40) (21/20) (7/20000) 10937 11250 137951 3706 151 576 2 11 (by decide +kernel))))
          (join
            (four (13/40) (21/20) (7/20000) 11250 11562 140231 3811 146 554 2 11 (by decide +kernel))
            (join
              (four (13/40) (21/20) (7/20000) 11562 11875 142460 3919 141 533 2 10 (by decide +kernel))
              (four (13/40) (21/20) (7/20000) 11875 12187 144634 4026 137 513 2 10 (by decide +kernel))))))
      (join
        (join
          (join
            (four (13/40) (21/20) (7/20000) 12187 12500 146803 4134 132 495 2 10 (by decide +kernel))
            (join
              (four (13/40) (21/20) (7/20000) 12500 12812 148967 4241 128 477 2 10 (by decide +kernel))
              (four (13/40) (21/20) (7/20000) 12812 13125 151134 4348 124 461 2 10 (by decide +kernel))))
          (join
            (four (13/40) (21/20) (7/20000) 13125 13750 155428 4559 117 431 2 10 (by decide +kernel))
            (join
              (four (13/40) (21/20) (7/20000) 13750 14375 159629 4773 111 404 2 9 (by decide +kernel))
              (four (13/40) (21/20) (7/20000) 14375 15000 163690 4989 105 380 2 9 (by decide +kernel)))))
        (join
          (join
            (four (13/40) (21/20) (7/20000) 15000 15625 167735 5204 99 359 2 9 (by decide +kernel))
            (join
              (four (13/40) (21/20) (7/20000) 15625 16250 171764 5418 94 340 2 9 (by decide +kernel))
              (four (13/40) (21/20) (7/20000) 16250 16875 175767 5629 90 322 2 9 (by decide +kernel))))
          (join
            (four (13/40) (21/20) (7/20000) 16875 17500 179738 5840 86 306 2 8 (by decide +kernel))
            (join
              (four (13/40) (21/20) (7/20000) 17500 18750 187293 6275 78 278 2 8 (by decide +kernel))
              (four (13/40) (21/20) (7/20000) 18750 20000 194795 6705 72 253 2 8 (by decide +kernel)))))))

set_option maxHeartbeats 5000000 in
theorem higher : Range (First (187/500) (79/200) (13/25000)) 0 20000 :=
  join
    (join
      (join
        (join
          (join
            (four (187/500) (79/200) (13/25000) 0 1250 34159 396 2240 12316 3 26 (by decide +kernel))
            (four (187/500) (79/200) (13/25000) 1250 1875 42948 600 1395 6749 3 21 (by decide +kernel)))
          (join
            (four (187/500) (79/200) (13/25000) 1875 2500 50639 807 988 4413 3 18 (by decide +kernel))
            (join
              (four (187/500) (79/200) (13/25000) 2500 2812 54218 911 861 3708 3 17 (by decide +kernel))
              (four (187/500) (79/200) (13/25000) 2812 3125 57653 1015 759 3175 3 16 (by decide +kernel)))))
        (join
          (join
            (four (187/500) (79/200) (13/25000) 3125 3437 60952 1118 678 2762 3 16 (by decide +kernel))
            (join
              (four (187/500) (79/200) (13/25000) 3437 3750 64134 1223 610 2431 3 15 (by decide +kernel))
              (four (187/500) (79/200) (13/25000) 3750 4062 67237 1327 554 2163 3 14 (by decide +kernel))))
          (join
            (four (187/500) (79/200) (13/25000) 4062 4375 70258 1432 506 1941 3 14 (by decide +kernel))
            (join
              (four (187/500) (79/200) (13/25000) 4375 4687 73195 1536 466 1756 3 13 (by decide +kernel))
              (four (187/500) (79/200) (13/25000) 4687 4843 74637 1589 448 1673 3 13 (by decide +kernel))))))
      (join
        (join
          (join
            (four (187/500) (79/200) (13/25000) 4843 5000 76066 1641 432 1597 3 13 (by decide +kernel))
            (four (187/500) (79/200) (13/25000) 5000 5156 77487 1693 416 1527 3 13 (by decide +kernel)))
          (join
            (four (187/500) (79/200) (13/25000) 5156 5312 78893 1745 401 1463 3 12 (by decide +kernel))
            (join
              (four (187/500) (79/200) (13/25000) 5312 5468 80266 1798 387 1403 3 12 (by decide +kernel))
              (four (187/500) (79/200) (13/25000) 5468 5625 81639 1850 374 1347 3 12 (by decide +kernel)))))
        (join
          (join
            (four (187/500) (79/200) (13/25000) 5625 5781 82988 1903 362 1294 3 12 (by decide +kernel))
            (join
              (four (187/500) (79/200) (13/25000) 5781 5937 84338 1955 350 1245 3 12 (by decide +kernel))
              (four (187/500) (79/200) (13/25000) 5937 6093 85688 2007 339 1200 3 12 (by decide +kernel))))
          (join
            (four (187/500) (79/200) (13/25000) 6093 6250 87015 2059 329 1156 3 11 (by decide +kernel))
            (join
              (four (187/500) (79/200) (13/25000) 6250 6406 88311 2112 319 1116 3 11 (by decide +kernel))
              (four (187/500) (79/200) (13/25000) 6406 6562 89599 2164 310 1078 3 11 (by decide +kernel)))))))
    (join
      (join
        (join
          (join
            (four (187/500) (79/200) (13/25000) 6562 6718 90880 2217 301 1042 3 11 (by decide +kernel))
            (four (187/500) (79/200) (13/25000) 6718 6875 92167 2269 293 1007 3 11 (by decide +kernel)))
          (join
            (four (187/500) (79/200) (13/25000) 6875 7031 93441 2321 285 976 3 11 (by decide +kernel))
            (join
              (four (187/500) (79/200) (13/25000) 7031 7187 94706 2373 278 945 3 11 (by decide +kernel))
              (four (187/500) (79/200) (13/25000) 7187 7343 95978 2425 270 917 3 11 (by decide +kernel)))))
        (join
          (join
            (four (187/500) (79/200) (13/25000) 7343 7500 97223 2477 264 889 3 10 (by decide +kernel))
            (join
              (four (187/500) (79/200) (13/25000) 7500 7812 99648 2583 251 838 3 10 (by decide +kernel))
              (four (187/500) (79/200) (13/25000) 7812 8125 102067 2688 239 792 3 10 (by decide +kernel))))
          (join
            (four (187/500) (79/200) (13/25000) 8125 8437 104469 2792 228 751 3 10 (by decide +kernel))
            (join
              (four (187/500) (79/200) (13/25000) 8437 8750 106867 2896 218 713 3 10 (by decide +kernel))
              (four (187/500) (79/200) (13/25000) 8750 9062 109225 2999 209 678 3 9 (by decide +kernel))))))
      (join
        (join
          (join
            (four (187/500) (79/200) (13/25000) 9062 9375 111512 3105 200 646 3 9 (by decide +kernel))
            (join
              (four (187/500) (79/200) (13/25000) 9375 9687 113782 3210 193 616 3 9 (by decide +kernel))
              (four (187/500) (79/200) (13/25000) 9687 10000 116051 3315 185 589 3 9 (by decide +kernel))))
          (join
            (four (187/500) (79/200) (13/25000) 10000 10625 120394 3530 171 540 2 10 (by decide +kernel))
            (join
              (four (187/500) (79/200) (13/25000) 10625 11250 124623 3745 160 497 2 9 (by decide +kernel))
              (four (187/500) (79/200) (13/25000) 11250 11875 128706 3965 149 460 2 9 (by decide +kernel)))))
        (join
          (join
            (four (187/500) (79/200) (13/25000) 11875 12500 132761 4182 140 427 2 9 (by decide +kernel))
            (join
              (four (187/500) (79/200) (13/25000) 12500 13750 140767 4613 124 373 2 8 (by decide +kernel))
              (four (187/500) (79/200) (13/25000) 13750 15000 148346 5055 110 330 2 8 (by decide +kernel))))
          (join
            (four (187/500) (79/200) (13/25000) 15000 16250 155851 5490 100 294 2 8 (by decide +kernel))
            (join
              (four (187/500) (79/200) (13/25000) 16250 17500 163227 5922 91 265 2 7 (by decide +kernel))
              (four (187/500) (79/200) (13/25000) 17500 20000 177189 6805 76 220 2 7 (by decide +kernel)))))))

set_option maxHeartbeats 5000000 in
theorem second : Range Second 0 20000 :=
  join
    (join
      (join
        (join
          (join
            (three 0 156 882 203 23923 (by decide +kernel))
            (three 156 312 1777 186 11974 (by decide +kernel)))
          (join
            (three 312 625 3609 166 5992 (by decide +kernel))
            (three 625 937 5480 154 4007 (by decide +kernel))))
        (join
          (join
            (three 937 1250 7398 145 3011 (by decide +kernel))
            (three 1250 1875 11341 133 2018 (by decide +kernel)))
          (join
            (three 1875 2500 15423 125 1520 (by decide +kernel))
            (join
              (three 2500 3125 19635 118 1223 (by decide +kernel))
              (three 3125 3750 23969 113 1024 (by decide +kernel))))))
      (join
        (join
          (join
            (three 3750 4375 28420 108 882 (by decide +kernel))
            (three 4375 5000 32981 104 776 (by decide +kernel)))
          (join
            (three 5000 6250 42420 97 627 (by decide +kernel))
            (three 6250 7500 52257 92 528 (by decide +kernel))))
        (join
          (join
            (three 7500 8750 62469 87 457 (by decide +kernel))
            (three 8750 10000 73038 83 404 (by decide +kernel)))
          (join
            (three 10000 11250 83949 79 364 (by decide +kernel))
            (join
              (three 11250 12500 95187 76 331 (by decide +kernel))
              (three 12500 13125 100926 75 316 (by decide +kernel)))))))
    (join
      (join
        (join
          (join
            (three 13125 13750 106741 73 304 (by decide +kernel))
            (three 13750 14375 112635 72 292 (by decide +kernel)))
          (join
            (three 14375 15000 118603 70 282 (by decide +kernel))
            (three 15000 15625 124646 69 272 (by decide +kernel))))
        (join
          (join
            (three 15625 16250 130763 68 263 (by decide +kernel))
            (three 16250 16875 136954 67 254 (by decide +kernel)))
          (join
            (three 16875 17500 143216 65 247 (by decide +kernel))
            (join
              (three 17500 17812 146367 65 243 (by decide +kernel))
              (three 17812 18125 149548 64 240 (by decide +kernel))))))
      (join
        (join
          (join
            (three 18125 18437 152736 64 236 (by decide +kernel))
            (three 18437 18750 155951 63 233 (by decide +kernel)))
          (join
            (three 18750 19062 159175 63 229 (by decide +kernel))
            (three 19062 19218 160793 62 229 (by decide +kernel))))
        (join
          (join
            (three 19218 19375 162424 62 227 (by decide +kernel))
            (three 19375 19531 164051 62 225 (by decide +kernel)))
          (join
            (three 19531 19687 165683 62 223 (by decide +kernel))
            (join
              (three 19687 19843 167318 61 223 (by decide +kernel))
              (three 19843 20000 168967 61 221 (by decide +kernel)))))))

end CernyBudget.Corner
