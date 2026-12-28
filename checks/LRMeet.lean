import ThreeGlobal.ExchangeLRMeetBound
import ThreeGlobal.ExchangeLRMarginsAction
import ThreeGlobal.ExchangeLRPlan
namespace LRMeet
open ThreePlane.Compute ThreePlane.Compute.LR
private def check (xs : List Nat) (w t g c d : Nat) : Bool :=
  let u := xs.filter (fun x => decide (0 < x))
  Signed.work u == w && Signed.MITM.traffic u == t && Signed.MITM.splitCharge u == g &&
    Signed.MITM.cost u == c && Signed.MITM.meet xs == d && Signed.MITM.adaptive xs == d &&
    Plan.solve xs == d
#guard check [] 1 2 2 0 1 -- empty scan
#guard check [0] 1 2 2 0 1 -- zero scan
#guard check [7] 2 3 3 2 0 -- lone group
#guard check [1, 3] 4 4 4 8 0 -- pair meet
#guard check [2, 2] 3 4 4 6 1 -- double group
#guard check [1, 2, 3, 4, 5, 6, 7, 8, 9, 17] 1024 64 64 465 21165 -- below scan
#guard check [1, 2, 3, 4, 5, 6, 7, 8, 9, 18] 1024 64 64 475 0 -- under scan
#guard check [1, 2, 3, 4, 5, 6, 7, 8, 9, 19] 1024 64 64 640 17846 -- edge meet
#guard check [1, 2, 3, 4, 5, 6, 7, 8, 9, 21] 1024 64 64 640 14360 -- above meet
#guard check [1, 2, 3, 4, 5, 6, 7, 8, 9, 20] 1024 64 64 640 0 -- odd meet
#guard check [25, 27, 29, 31, 33, 35, 37, 39] 256 32 32 256 11626022 -- tie8 meet
#guard check [44, 45, 46, 47, 48, 49, 50, 51, 52] 512 48 48 432 3839211069 -- tie9 meet
#guard check [44, 45, 46, 47, 48, 49, 50, 51, 53] 512 48 48 432 0 -- odd9 meet
#guard check [46, 46, 46, 47, 47, 47, 48, 48, 49, 49, 50, 53] 576 48 48 576 301402512403164 -- tie12 meet
#guard check [46, 46, 46, 47, 47, 47, 48, 48, 49, 50, 50, 52] 576 52 52 624 301854028726574 -- cross12 meet
#guard check [0, 19, 1, 9, 2, 8, 3, 7, 4, 6, 5, 0] 1024 64 64 640 17846 -- padded meet
#guard check [25, 26, 27, 28, 29, 30, 31, 32, 226] 512 48 48 432 7 -- near meet
#guard check [25, 26, 27, 28, 29, 30, 31, 32, 228] 512 48 48 432 1 -- sat meet
#guard check [25, 26, 27, 28, 29, 30, 31, 32, 230] 512 48 48 432 0 -- over meet
#guard check [1, 2, 4, 8, 16, 32, 64, 128, 1180591620717411303424, 1180591620717411303427] 1024 64 64 640 9845549 -- wild meet
#guard check [1180591620717411303424, 1180591620717411303425, 1180591620717411303426, 1180591620717411303427, 1180591620717411303428, 1180591620717411303429, 1180591620717411303430, 1180591620717411303431, 1180591620717411303432, 1180591620717411303434] 1024 64 64 640 776968528078646955391884644974092124531881171033081518368166439533024507621112943074757219607721324053842824724577582527967575951210973027933097625 -- cluster meet
#guard check [1180591620717411303424, 1180591620717411303425, 1180591620717411303426, 1180591620717411303427, 1180591620717411303425, 1180591620717411303424, 1180591620717411303428, 1180591620717411303425, 1180591620717411303426, 1180591620717411303427, 1180591620717411303424, 1180591620717411303431] 576 48 48 576 834376460244944465233724166785753412512339146059474541582634977279634888717115940229586461828662717593997270021295639990517813776308191807331165278175107822137641254869031760432837987139725 -- repeat meet
#guard Signed.MITM.atCenter [2,2] 3 0 == (-1 : Int)
#guard Signed.MITM.request 2 (3,-4) == (0,0)
#guard Signed.MITM.request 2 (2,-4) == (0,-4)
#guard Signed.MITM.falling 2 5 == #[1,-2,1,0,0]
#guard Signed.MITM.rising 3 5 == #[1,4,10,20,35]
#guard Signed.MITM.evaluate 0 [(2, -3), (5, -1), (2, 4), (0, 2)] [(5, -2), (2, 4), (2, -3), (0, 3), (6, 7)] == (8 : Int)
#guard Signed.MITM.evaluate 4 [(2, -3), (5, -1), (2, 4), (0, 2)] [(5, -2), (2, 4), (2, -3), (0, 3), (6, 7)] == (-359 : Int)
#guard algorithm 2 0 (Margins.labels [] 0 0) == .positive 1 []
#guard algorithm 2 0 (Margins.labels [0, 0] 0 0) == .positive 1 []
#guard algorithm 2 10 (Margins.labels [0, 2, 0, 5, 3] 4 6) == .positive 11 [(11,1)]
#guard algorithm 2 6 (Margins.labels [2, 2, 2] 3 3) == .positive 7 [(7,1)]
#guard algorithm 2 6 (Margins.labels [1, 2, 3] 6 0) == .positive 1 []
#guard algorithm 2 4722366482869645213705 (Margins.labels [1180591620717411303424, 1180591620717411303425, 1180591620717411303426, 1180591620717411303427, 0, 1, 2] 2361183241434822606849 2361183241434822606856) == .positive 6582018229284824168661690627476646938321302864237982935225991200 [(6582018229284824168661690627476646938321302864237982935225991200,1)]
#guard algorithm 2 3 (Margins.labels [2,1] 1 1) == .invalid (.area 5 6)
#guard algorithm 2 87 [[2, 1], [4, 2], [6, 3], [8, 4], [10, 5], [12, 6], [14, 7], [16, 8], [18, 9], [29, 10]] == .positive 17846 [(17846,1)]
#guard algorithm 32 2 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 19].map fun x => List.replicate x 1) == .positive 17846 [(17846,1)]
end LRMeet
run_cmd Lean.logInfo "Matched LR split sweep controls"
