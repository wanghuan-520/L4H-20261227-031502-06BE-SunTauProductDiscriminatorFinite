import ConcreteSeparators
import RecordAssembly
import Mathlib.Tactic.NormNum.Prime

namespace SunTauData

theorem separates_1 : sunSeparates 1 1 :=
  SunRecords.separates_of_table _ ((by decide : 1 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 1 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_1

theorem separates_2 : sunSeparates 2 7 :=
  SunRecords.separates_of_table _ ((by decide : 2 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 2 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_2

theorem prime_7 : Nat.Prime 7 := by norm_num

theorem separates_3 : sunSeparates 3 11 :=
  SunRecords.separates_of_table _ ((by decide : 3 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 3 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_3

theorem prime_11 : Nat.Prime 11 := by norm_num

theorem separates_5 : sunSeparates 5 13 :=
  SunRecords.separates_of_table _ ((by decide : 5 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 5 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_5

theorem prime_13 : Nat.Prime 13 := by norm_num

theorem separates_6 : sunSeparates 6 19 :=
  SunRecords.separates_of_table _ ((by decide : 6 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 6 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_6

theorem prime_19 : Nat.Prime 19 := by norm_num

theorem separates_9 : sunSeparates 9 29 :=
  SunRecords.separates_of_table _ ((by decide : 9 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 9 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_9

theorem prime_29 : Nat.Prime 29 := by norm_num

theorem separates_10 : sunSeparates 10 43 :=
  SunRecords.separates_of_table _ ((by decide : 10 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 10 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_10

theorem prime_43 : Nat.Prime 43 := by norm_num

theorem separates_11 : sunSeparates 11 47 :=
  SunRecords.separates_of_table _ ((by decide : 11 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 11 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_11

theorem prime_47 : Nat.Prime 47 := by norm_num

theorem separates_16 : sunSeparates 16 89 :=
  SunRecords.separates_of_table _ ((by decide : 16 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 16 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_16

theorem prime_89 : Nat.Prime 89 := by norm_num

theorem separates_18 : sunSeparates 18 97 :=
  SunRecords.separates_of_table _ ((by decide : 18 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 18 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_18

theorem prime_97 : Nat.Prime 97 := by norm_num

theorem separates_26 : sunSeparates 26 173 :=
  SunRecords.separates_of_table _ ((by decide : 26 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 26 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_26

theorem prime_173 : Nat.Prime 173 := by norm_num

theorem separates_33 : sunSeparates 33 257 :=
  SunRecords.separates_of_table _ ((by decide : 33 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 33 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_33

theorem prime_257 : Nat.Prime 257 := by norm_num

theorem separates_35 : sunSeparates 35 397 :=
  SunRecords.separates_of_table _ ((by decide : 35 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 35 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_35

theorem prime_397 : Nat.Prime 397 := by norm_num

theorem separates_36 : sunSeparates 36 433 :=
  SunRecords.separates_of_table _ ((by decide : 36 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 36 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_36

theorem prime_433 : Nat.Prime 433 := by norm_num

theorem separates_37 : sunSeparates 37 625 :=
  SunRecords.separates_of_table _ ((by decide : 37 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 37 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_37

theorem separates_51 : sunSeparates 51 641 :=
  SunRecords.separates_of_table _ ((by decide : 51 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 51 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_51

theorem prime_641 : Nat.Prime 641 := by norm_num

theorem separates_64 : sunSeparates 64 751 :=
  SunRecords.separates_of_table _ ((by decide : 64 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 64 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_64

theorem prime_751 : Nat.Prime 751 := by norm_num

theorem separates_65 : sunSeparates 65 1153 :=
  SunRecords.separates_of_table _ ((by decide : 65 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 65 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_65

theorem prime_1153 : Nat.Prime 1153 := by norm_num

theorem separates_76 : sunSeparates 76 1831 :=
  SunRecords.separates_of_table _ ((by decide : 76 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 76 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_76

theorem prime_1831 : Nat.Prime 1831 := by norm_num

theorem separates_81 : sunSeparates 81 1993 :=
  SunRecords.separates_of_table _ ((by decide : 81 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 81 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_81

theorem prime_1993 : Nat.Prime 1993 := by norm_num

theorem separates_111 : sunSeparates 111 2251 :=
  SunRecords.separates_of_table _ ((by decide : 111 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 111 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_111

theorem prime_2251 : Nat.Prime 2251 := by norm_num

theorem separates_114 : sunSeparates 114 2719 :=
  SunRecords.separates_of_table _ ((by decide : 114 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 114 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_114

theorem prime_2719 : Nat.Prime 2719 := by norm_num

theorem separates_123 : sunSeparates 123 2797 :=
  SunRecords.separates_of_table _ ((by decide : 123 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 123 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_123

theorem prime_2797 : Nat.Prime 2797 := by norm_num

theorem separates_130 : sunSeparates 130 3571 :=
  SunRecords.separates_of_table _ ((by decide : 130 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 130 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_130

theorem prime_3571 : Nat.Prime 3571 := by norm_num

theorem separates_157 : sunSeparates 157 3623 :=
  SunRecords.separates_of_table _ ((by decide : 157 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 157 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_157

theorem prime_3623 : Nat.Prime 3623 := by norm_num

theorem separates_166 : sunSeparates 166 4451 :=
  SunRecords.separates_of_table _ ((by decide : 166 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 166 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_166

theorem prime_4451 : Nat.Prime 4451 := by norm_num

theorem separates_177 : sunSeparates 177 6529 :=
  SunRecords.separates_of_table _ ((by decide : 177 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 177 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_177

theorem prime_6529 : Nat.Prime 6529 := by norm_num

theorem separates_186 : sunSeparates 186 7069 :=
  SunRecords.separates_of_table _ ((by decide : 186 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 186 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_186

theorem prime_7069 : Nat.Prime 7069 := by norm_num

theorem separates_226 : sunSeparates 226 7349 :=
  SunRecords.separates_of_table _ ((by decide : 226 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 226 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_226

theorem prime_7349 : Nat.Prime 7349 := by norm_num

theorem separates_237 : sunSeparates 237 10103 :=
  SunRecords.separates_of_table _ ((by decide : 237 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 237 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_237

theorem prime_10103 : Nat.Prime 10103 := by norm_num

theorem separates_300 : sunSeparates 300 11593 :=
  SunRecords.separates_of_table _ ((by decide : 300 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 300 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_300

theorem prime_11593 : Nat.Prime 11593 := by norm_num

theorem separates_316 : sunSeparates 316 17341 :=
  SunRecords.separates_of_table _ ((by decide : 316 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 316 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_316

theorem prime_17341 : Nat.Prime 17341 := by norm_num

theorem separates_347 : sunSeparates 347 18301 :=
  SunRecords.separates_of_table _ ((by decide : 347 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 347 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_347

theorem prime_18301 : Nat.Prime 18301 := by norm_num

theorem separates_364 : sunSeparates 364 20639 :=
  SunRecords.separates_of_table _ ((by decide : 364 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 364 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_364

theorem prime_20639 : Nat.Prime 20639 := by norm_num

theorem separates_448 : sunSeparates 448 23873 :=
  SunRecords.separates_of_table _ ((by decide : 448 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 448 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_448

theorem prime_23873 : Nat.Prime 23873 := by norm_num

theorem separates_469 : sunSeparates 469 32561 :=
  SunRecords.separates_of_table _ ((by decide : 469 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 469 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_469

theorem prime_32561 : Nat.Prime 32561 := by norm_num

theorem separates_483 : sunSeparates 483 36293 :=
  SunRecords.separates_of_table _ ((by decide : 483 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 483 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_483

theorem prime_36293 : Nat.Prime 36293 := by norm_num

theorem separates_490 : sunSeparates 490 37117 :=
  SunRecords.separates_of_table _ ((by decide : 490 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 490 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_490

theorem prime_37117 : Nat.Prime 37117 := by norm_num

theorem separates_500 : sunSeparates 500 38119 :=
  SunRecords.separates_of_table _ ((by decide : 500 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 500 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_500

theorem prime_38119 : Nat.Prime 38119 := by norm_num

theorem separates_561 : sunSeparates 561 43397 :=
  SunRecords.separates_of_table _ ((by decide : 561 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 561 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_561

theorem prime_43397 : Nat.Prime 43397 := by norm_num

theorem separates_596 : sunSeparates 596 45139 :=
  SunRecords.separates_of_table _ ((by decide : 596 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 596 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_596

theorem prime_45139 : Nat.Prime 45139 := by norm_num

theorem separates_612 : sunSeparates 612 46901 :=
  SunRecords.separates_of_table _ ((by decide : 612 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 612 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_612

theorem prime_46901 : Nat.Prime 46901 := by norm_num

theorem separates_617 : sunSeparates 617 52937 :=
  SunRecords.separates_of_table _ ((by decide : 617 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 617 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_617

theorem prime_52937 : Nat.Prime 52937 := by norm_num

theorem separates_624 : sunSeparates 624 59083 :=
  SunRecords.separates_of_table _ ((by decide : 624 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 624 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_624

theorem prime_59083 : Nat.Prime 59083 := by norm_num

theorem separates_677 : sunSeparates 677 62071 :=
  SunRecords.separates_of_table _ ((by decide : 677 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 677 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_677

theorem prime_62071 : Nat.Prime 62071 := by norm_num

theorem separates_680 : sunSeparates 680 74377 :=
  SunRecords.separates_of_table _ ((by decide : 680 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 680 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_680

theorem prime_74377 : Nat.Prime 74377 := by norm_num

theorem separates_731 : sunSeparates 731 75937 :=
  SunRecords.separates_of_table _ ((by decide : 731 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 731 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_731

theorem prime_75937 : Nat.Prime 75937 := by norm_num

theorem separates_748 : sunSeparates 748 82729 :=
  SunRecords.separates_of_table _ ((by decide : 748 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 748 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_748

theorem prime_82729 : Nat.Prime 82729 := by norm_num

theorem separates_779 : sunSeparates 779 90697 :=
  SunRecords.separates_of_table _ ((by decide : 779 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 779 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_779

theorem prime_90697 : Nat.Prime 90697 := by norm_num

theorem separates_794 : sunSeparates 794 92993 :=
  SunRecords.separates_of_table _ ((by decide : 794 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 794 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_794

theorem prime_92993 : Nat.Prime 92993 := by norm_num

theorem separates_918 : sunSeparates 918 95707 :=
  SunRecords.separates_of_table _ ((by decide : 918 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 918 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_918

theorem prime_95707 : Nat.Prime 95707 := by norm_num

theorem separates_941 : sunSeparates 941 104231 :=
  SunRecords.separates_of_table _ ((by decide : 941 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 941 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_941

theorem prime_104231 : Nat.Prime 104231 := by norm_num

theorem separates_971 : sunSeparates 971 106187 :=
  SunRecords.separates_of_table _ ((by decide : 971 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 971 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_971

theorem prime_106187 : Nat.Prime 106187 := by norm_num

theorem separates_987 : sunSeparates 987 139591 :=
  SunRecords.separates_of_table _ ((by decide : 987 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 987 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_987

theorem prime_139591 : Nat.Prime 139591 := by norm_num

theorem separates_1057 : sunSeparates 1057 145549 :=
  SunRecords.separates_of_table _ ((by decide : 1057 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 1057 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_1057

theorem prime_145549 : Nat.Prime 145549 := by norm_num

theorem separates_1163 : sunSeparates 1163 155327 :=
  SunRecords.separates_of_table _ ((by decide : 1163 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 1163 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_1163

theorem prime_155327 : Nat.Prime 155327 := by norm_num

theorem separates_1245 : sunSeparates 1245 197117 :=
  SunRecords.separates_of_table _ ((by decide : 1245 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 1245 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_1245

theorem prime_197117 : Nat.Prime 197117 := by norm_num

theorem separates_1389 : sunSeparates 1389 224209 :=
  SunRecords.separates_of_table _ ((by decide : 1389 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 1389 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_1389

theorem prime_224209 : Nat.Prime 224209 := by norm_num

theorem separates_1435 : sunSeparates 1435 224443 :=
  SunRecords.separates_of_table _ ((by decide : 1435 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 1435 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_1435

theorem prime_224443 : Nat.Prime 224443 := by norm_num

theorem separates_1487 : sunSeparates 1487 225347 :=
  SunRecords.separates_of_table _ ((by decide : 1487 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 1487 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_1487

theorem prime_225347 : Nat.Prime 225347 := by norm_num

theorem separates_1534 : sunSeparates 1534 292709 :=
  SunRecords.separates_of_table _ ((by decide : 1534 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 1534 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_1534

theorem prime_292709 : Nat.Prime 292709 := by norm_num

theorem separates_1635 : sunSeparates 1635 295769 :=
  SunRecords.separates_of_table _ ((by decide : 1635 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 1635 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_1635

theorem prime_295769 : Nat.Prime 295769 := by norm_num

theorem separates_1747 : sunSeparates 1747 324589 :=
  SunRecords.separates_of_table _ ((by decide : 1747 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 1747 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_1747

theorem prime_324589 : Nat.Prime 324589 := by norm_num

theorem separates_1887 : sunSeparates 1887 418219 :=
  SunRecords.separates_of_table _ ((by decide : 1887 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 1887 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_1887

theorem prime_418219 : Nat.Prime 418219 := by norm_num

theorem separates_1946 : sunSeparates 1946 435103 :=
  SunRecords.separates_of_table _ ((by decide : 1946 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 1946 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_1946

theorem prime_435103 : Nat.Prime 435103 := by norm_num

theorem separates_2003 : sunSeparates 2003 442399 :=
  SunRecords.separates_of_table _ ((by decide : 2003 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 2003 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_2003

theorem prime_442399 : Nat.Prime 442399 := by norm_num

theorem separates_2441 : sunSeparates 2441 485833 :=
  SunRecords.separates_of_table _ ((by decide : 2441 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 2441 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_2441

theorem prime_485833 : Nat.Prime 485833 := by norm_num

theorem separates_2673 : sunSeparates 2673 636287 :=
  SunRecords.separates_of_table _ ((by decide : 2673 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 2673 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_2673

theorem prime_636287 : Nat.Prime 636287 := by norm_num

theorem separates_2877 : sunSeparates 2877 712631 :=
  SunRecords.separates_of_table _ ((by decide : 2877 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 2877 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_2877

theorem prime_712631 : Nat.Prime 712631 := by norm_num

theorem separates_3210 : sunSeparates 3210 836789 :=
  SunRecords.separates_of_table _ ((by decide : 3210 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 3210 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_3210

theorem prime_836789 : Nat.Prime 836789 := by norm_num

theorem separates_3476 : sunSeparates 3476 1149737 :=
  SunRecords.separates_of_table _ ((by decide : 3476 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 3476 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_3476

theorem prime_1149737 : Nat.Prime 1149737 := by norm_num

theorem separates_3536 : sunSeparates 3536 1164287 :=
  SunRecords.separates_of_table _ ((by decide : 3536 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 3536 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_3536

theorem prime_1164287 : Nat.Prime 1164287 := by norm_num

theorem separates_3666 : sunSeparates 3666 1274297 :=
  SunRecords.separates_of_table _ ((by decide : 3666 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 3666 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_3666

theorem prime_1274297 : Nat.Prime 1274297 := by norm_num

theorem separates_3952 : sunSeparates 3952 1388791 :=
  SunRecords.separates_of_table _ ((by decide : 3952 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 3952 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_3952

theorem prime_1388791 : Nat.Prime 1388791 := by norm_num

theorem separates_4053 : sunSeparates 4053 1605313 :=
  SunRecords.separates_of_table _ ((by decide : 4053 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 4053 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_4053

theorem prime_1605313 : Nat.Prime 1605313 := by norm_num

theorem separates_4264 : sunSeparates 4264 1703501 :=
  SunRecords.separates_of_table _ ((by decide : 4264 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 4264 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_4264

theorem prime_1703501 : Nat.Prime 1703501 := by norm_num

theorem separates_4279 : sunSeparates 4279 1705843 :=
  SunRecords.separates_of_table _ ((by decide : 4279 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 4279 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_4279

theorem prime_1705843 : Nat.Prime 1705843 := by norm_num

theorem separates_4357 : sunSeparates 4357 1932503 :=
  SunRecords.separates_of_table _ ((by decide : 4357 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 4357 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_4357

theorem prime_1932503 : Nat.Prime 1932503 := by norm_num

theorem separates_4450 : sunSeparates 4450 1996417 :=
  SunRecords.separates_of_table _ ((by decide : 4450 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 4450 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_4450

theorem prime_1996417 : Nat.Prime 1996417 := by norm_num

theorem separates_5111 : sunSeparates 5111 2221633 :=
  SunRecords.separates_of_table _ ((by decide : 5111 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 5111 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_5111

theorem prime_2221633 : Nat.Prime 2221633 := by norm_num

theorem separates_5238 : sunSeparates 5238 2434063 :=
  SunRecords.separates_of_table _ ((by decide : 5238 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 5238 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_5238

theorem prime_2434063 : Nat.Prime 2434063 := by norm_num

theorem separates_5489 : sunSeparates 5489 2488709 :=
  SunRecords.separates_of_table _ ((by decide : 5489 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 5489 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_5489

theorem prime_2488709 : Nat.Prime 2488709 := by norm_num

theorem separates_5562 : sunSeparates 5562 3217771 :=
  SunRecords.separates_of_table _ ((by decide : 5562 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 5562 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_5562

theorem prime_3217771 : Nat.Prime 3217771 := by norm_num

theorem separates_5970 : sunSeparates 5970 3289387 :=
  SunRecords.separates_of_table _ ((by decide : 5970 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 5970 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_5970

theorem prime_3289387 : Nat.Prime 3289387 := by norm_num

theorem separates_6096 : sunSeparates 6096 3455269 :=
  SunRecords.separates_of_table _ ((by decide : 6096 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 6096 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_6096

theorem prime_3455269 : Nat.Prime 3455269 := by norm_num

theorem separates_6151 : sunSeparates 6151 3560587 :=
  SunRecords.separates_of_table _ ((by decide : 6151 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 6151 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_6151

theorem prime_3560587 : Nat.Prime 3560587 := by norm_num

theorem separates_6406 : sunSeparates 6406 3678949 :=
  SunRecords.separates_of_table _ ((by decide : 6406 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 6406 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_6406

theorem prime_3678949 : Nat.Prime 3678949 := by norm_num

theorem separates_6556 : sunSeparates 6556 3882773 :=
  SunRecords.separates_of_table _ ((by decide : 6556 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 6556 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_6556

theorem prime_3882773 : Nat.Prime 3882773 := by norm_num

theorem separates_6603 : sunSeparates 6603 4031597 :=
  SunRecords.separates_of_table _ ((by decide : 6603 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 6603 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_6603

theorem prime_4031597 : Nat.Prime 4031597 := by norm_num

theorem separates_6958 : sunSeparates 6958 4071869 :=
  SunRecords.separates_of_table _ ((by decide : 6958 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 6958 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_6958

theorem prime_4071869 : Nat.Prime 4071869 := by norm_num

theorem separates_7269 : sunSeparates 7269 4486099 :=
  SunRecords.separates_of_table _ ((by decide : 7269 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 7269 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_7269

theorem prime_4486099 : Nat.Prime 4486099 := by norm_num

theorem separates_7661 : sunSeparates 7661 4845881 :=
  SunRecords.separates_of_table _ ((by decide : 7661 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 7661 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_7661

theorem prime_4845881 : Nat.Prime 4845881 := by norm_num

theorem separates_7754 : sunSeparates 7754 5491373 :=
  SunRecords.separates_of_table _ ((by decide : 7754 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 7754 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_7754

theorem prime_5491373 : Nat.Prime 5491373 := by norm_num

theorem separates_8812 : sunSeparates 8812 5643181 :=
  SunRecords.separates_of_table _ ((by decide : 8812 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 8812 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_8812

theorem prime_5643181 : Nat.Prime 5643181 := by norm_num

theorem separates_9050 : sunSeparates 9050 6302519 :=
  SunRecords.separates_of_table _ ((by decide : 9050 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 9050 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_9050

theorem prime_6302519 : Nat.Prime 6302519 := by norm_num

theorem separates_9766 : sunSeparates 9766 7151279 :=
  SunRecords.separates_of_table _ ((by decide : 9766 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 9766 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_9766

theorem prime_7151279 : Nat.Prime 7151279 := by norm_num

theorem separates_10091 : sunSeparates 10091 7447801 :=
  SunRecords.separates_of_table _ ((by decide : 10091 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 10091 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_10091

theorem prime_7447801 : Nat.Prime 7447801 := by norm_num

theorem separates_10761 : sunSeparates 10761 9558841 :=
  SunRecords.separates_of_table _ ((by decide : 10761 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 10761 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_10761

theorem prime_9558841 : Nat.Prime 9558841 := by norm_num

theorem separates_11581 : sunSeparates 11581 9987569 :=
  SunRecords.separates_of_table _ ((by decide : 11581 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 11581 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_11581

theorem prime_9987569 : Nat.Prime 9987569 := by norm_num

theorem separates_13407 : sunSeparates 13407 11281463 :=
  SunRecords.separates_of_table _ ((by decide : 13407 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 13407 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_13407

theorem prime_11281463 : Nat.Prime 11281463 := by norm_num

theorem separates_13585 : sunSeparates 13585 13798349 :=
  SunRecords.separates_of_table _ ((by decide : 13585 ≤ 13585).trans table_length.ge)
    (fun i hi => read_product i (hi.trans_le ((by decide : 13585 ≤ 13585).trans table_length.ge)))
    (by decide) SunRecords.Data.separator_13585

theorem prime_13798349 : Nat.Prime 13798349 := by norm_num

end SunTauData

#print axioms SunTauData.separates_13585
#print axioms SunTauData.prime_13798349
