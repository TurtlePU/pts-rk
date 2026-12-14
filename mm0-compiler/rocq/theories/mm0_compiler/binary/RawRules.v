(** Generated from the pinned CombinatoryPTS-rk.mm0 by raw-rules.py.
    Physical definitions are retained for the MM0 Unfold instructions. *)
From Stdlib Require Import Lists.List NArith.NArith.
From PTSrk.MM0Compiler.Binary Require Import Raw.
Import ListNotations.
Local Open Scope N_scope.
Definition definition (id : N) : option term := match id with
  | 9 => Some (node 1 [(node 0 [])])
  | 10 => Some (node 1 [(node 9 [])])
  | 11 => Some (node 1 [(node 10 [])])
  | 12 => Some (node 1 [(node 11 [])])
  | 13 => Some (node 1 [(node 1 [(node 12 [])])])
  | 14 => Some (node 3 [(node 0 [])])
  | 15 => Some (node 3 [(node 9 [])])
  | 16 => Some (node 3 [(node 10 [])])
  | 17 => Some (node 3 [(node 11 [])])
  | 18 => Some (node 3 [(node 12 [])])
  | 25 => Some (node 8 [(node 2 [(param 0)]);(node 0 []);(node 7 [])])
  | 26 => Some (node 8 [(node 2 [(param 0)]);(node 0 []);(node 8 [(node 14 []);(param 0);(node 7 [])])])
  | 27 => Some (node 8 [(node 2 [(param 0)]);(node 0 []);(node 8 [(node 2 [(param 1)]);(node 0 []);(node 8 [(node 15 []);(param 0);(node 8 [(node 15 []);(param 1);(node 7 [])])])])])
  | 28 => Some (node 8 [(node 2 [(param 0)]);(node 0 []);(node 8 [(node 5 [(node 14 []);(node 2 [(param 1)])]);(node 1 [(param 0)]);(node 7 [])])])
  | 29 => Some (node 8 [(node 2 [(param 0)]);(node 0 []);(node 8 [(node 5 [(node 14 []);(node 2 [(param 1)])]);(node 1 [(param 0)]);(node 8 [(node 15 []);(param 0);(node 7 [])])])])
  | 30 => Some (node 8 [(node 2 [(param 0)]);(node 0 []);(node 8 [(node 5 [(node 14 []);(node 2 [(param 1)])]);(node 1 [(param 0)]);(node 8 [(node 5 [(node 15 []);(node 5 [(node 4 [(node 15 []);(node 14 [])]);(node 2 [(param 2)])])]);(param 3);(node 8 [(node 5 [(node 16 []);(node 5 [(node 4 [(node 16 []);(node 14 [])]);(node 4 [(node 4 [(node 16 []);(node 15 [])]);(node 14 [])])])]);(param 4);(node 8 [(node 5 [(node 17 []);(node 4 [(node 17 []);(node 14 [])])]);(param 5);(node 8 [(node 18 []);(param 0);(node 7 [])])])])])])])
  | _ => None end.

Definition rules : list rule := [
  (* le0 *) Rule 1 [] (node 19 [(node 0 []);(param 0)]);
  (* les *) Rule 2 [(node 19 [(param 0);(param 1)])] (node 19 [(node 1 [(param 0)]);(node 1 [(param 1)])]);
  (* lt0 *) Rule 1 [] (node 20 [(node 0 []);(node 1 [(param 0)])]);
  (* lts *) Rule 2 [(node 20 [(param 0);(param 1)])] (node 20 [(node 1 [(param 0)]);(node 1 [(param 1)])]);
  (* max0 *) Rule 1 [] (node 21 [(node 0 []);(param 0);(param 0)]);
  (* maxz *) Rule 1 [] (node 21 [(param 0);(node 0 []);(param 0)]);
  (* maxs *) Rule 3 [(node 21 [(param 0);(param 1);(param 2)])] (node 21 [(node 1 [(param 0)]);(node 1 [(param 1)]);(node 1 [(param 2)])]);
  (* lu *) Rule 2 [] (node 22 [(param 0);(node 2 [(param 1)]);(node 2 [(param 1)])]);
  (* lvlo *) Rule 2 [(node 20 [(param 1);(param 0)])] (node 22 [(param 0);(node 3 [(param 1)]);(node 3 [(param 1)])]);
  (* lvhi *) Rule 2 [(node 19 [(param 0);(param 1)])] (node 22 [(param 0);(node 3 [(param 1)]);(node 3 [(node 1 [(param 1)])])]);
  (* la *) Rule 5 [(node 22 [(param 0);(param 1);(param 2)]);(node 22 [(param 0);(param 3);(param 4)])] (node 22 [(param 0);(node 4 [(param 1);(param 3)]);(node 4 [(param 2);(param 4)])]);
  (* lp *) Rule 5 [(node 22 [(param 0);(param 1);(param 2)]);(node 22 [(node 1 [(param 0)]);(param 3);(param 4)])] (node 22 [(param 0);(node 5 [(param 1);(param 3)]);(node 5 [(param 2);(param 4)])]);
  (* ll *) Rule 5 [(node 22 [(param 0);(param 1);(param 2)]);(node 22 [(node 1 [(param 0)]);(param 3);(param 4)])] (node 22 [(param 0);(node 6 [(param 1);(param 3)]);(node 6 [(param 2);(param 4)])]);
  (* su *) Rule 3 [] (node 23 [(param 0);(param 2);(node 2 [(param 1)]);(node 2 [(param 1)])]);
  (* svlo *) Rule 3 [(node 20 [(param 1);(param 0)])] (node 23 [(param 0);(param 2);(node 3 [(param 1)]);(node 3 [(param 1)])]);
  (* sveq *) Rule 2 [] (node 23 [(param 0);(param 1);(node 3 [(param 0)]);(param 1)]);
  (* svhi *) Rule 3 [(node 19 [(param 0);(param 1)])] (node 23 [(param 0);(param 2);(node 3 [(node 1 [(param 1)])]);(node 3 [(param 1)])]);
  (* sa *) Rule 6 [(node 23 [(param 0);(param 1);(param 2);(param 3)]);(node 23 [(param 0);(param 1);(param 4);(param 5)])] (node 23 [(param 0);(param 1);(node 4 [(param 2);(param 4)]);(node 4 [(param 3);(param 5)])]);
  (* sp *) Rule 7 [(node 23 [(param 0);(param 1);(param 3);(param 4)]);(node 22 [(node 0 []);(param 1);(param 2)]);(node 23 [(node 1 [(param 0)]);(param 2);(param 5);(param 6)])] (node 23 [(param 0);(param 1);(node 5 [(param 3);(param 5)]);(node 5 [(param 4);(param 6)])]);
  (* sl *) Rule 7 [(node 23 [(param 0);(param 1);(param 3);(param 4)]);(node 22 [(node 0 []);(param 1);(param 2)]);(node 23 [(node 1 [(param 0)]);(param 2);(param 5);(param 6)])] (node 23 [(param 0);(param 1);(node 6 [(param 3);(param 5)]);(node 6 [(param 4);(param 6)])]);
  (* rr *) Rule 1 [] (node 24 [(param 0);(param 0)]);
  (* rt *) Rule 3 [(node 24 [(param 0);(param 1)]);(node 24 [(param 1);(param 2)])] (node 24 [(param 0);(param 2)]);
  (* rb *) Rule 4 [(node 23 [(node 0 []);(param 2);(param 1);(param 3)])] (node 24 [(node 4 [(node 6 [(param 0);(param 1)]);(param 2)]);(param 3)]);
  (* ra *) Rule 4 [(node 24 [(param 0);(param 1)]);(node 24 [(param 2);(param 3)])] (node 24 [(node 4 [(param 0);(param 2)]);(node 4 [(param 1);(param 3)])]);
  (* rp *) Rule 4 [(node 24 [(param 0);(param 1)]);(node 24 [(param 2);(param 3)])] (node 24 [(node 5 [(param 0);(param 2)]);(node 5 [(param 1);(param 3)])]);
  (* rl *) Rule 4 [(node 24 [(param 0);(param 1)]);(node 24 [(param 2);(param 3)])] (node 24 [(node 6 [(param 0);(param 2)]);(node 6 [(param 1);(param 3)])]);
  (* st *) Rule 6 [(node 21 [(node 1 [(param 0)]);(node 1 [(param 1)]);(param 3)]);(node 21 [(param 3);(param 2);(param 4)]);(node 21 [(node 1 [(param 0)]);(param 1);(param 5)])] (node 31 [(param 0);(param 1);(param 2);(node 30 [(param 0);(param 1);(param 2);(param 3);(param 4);(param 5)])]);
  (* p0 *) Rule 1 [] (node 32 [(node 0 []);(param 0);(node 7 [])]);
  (* ps *) Rule 5 [(node 32 [(param 0);(param 3);(param 4)])] (node 32 [(node 1 [(param 0)]);(node 8 [(param 2);(param 1);(param 3)]);(node 8 [(param 2);(param 1);(param 4)])]);
  (* f0 *) Rule 2 [] (node 33 [(node 0 []);(node 7 []);(param 0);(param 1);(param 0);(param 1)]);
  (* fp *) Rule 8 [(node 33 [(node 0 []);(param 7);(param 4);(param 5);(param 6);(node 2 [(param 1)])]);(node 21 [(node 1 [(param 0)]);(param 1);(param 2)])] (node 33 [(node 0 []);(node 8 [(param 3);(param 0);(param 7)]);(param 4);(param 5);(node 5 [(param 3);(param 6)]);(node 2 [(param 2)])]);
  (* fl *) Rule 8 [(node 33 [(param 0);(param 7);(param 3);(param 4);(param 5);(param 6)])] (node 33 [(node 1 [(param 0)]);(node 8 [(param 2);(param 1);(param 7)]);(param 3);(param 4);(node 6 [(param 2);(param 5)]);(node 5 [(param 2);(param 6)])]);
  (* coreI *) Rule 3 [(node 33 [(node 10 []);(node 26 [(param 0)]);(node 14 []);(node 15 []);(param 1);(param 2)])] (node 34 [(param 1);(param 2)]);
  (* coreK *) Rule 4 [(node 33 [(node 12 []);(node 27 [(param 0);(param 1)]);(node 15 []);(node 17 []);(param 2);(param 3)])] (node 34 [(param 2);(param 3)]);
  (* coreS *) Rule 6 [(node 31 [(param 0);(param 1);(param 2);(param 3)]);(node 33 [(node 13 []);(param 3);(node 4 [(node 4 [(node 16 []);(node 14 [])]);(node 4 [(node 15 []);(node 14 [])])]);(node 4 [(node 4 [(node 17 []);(node 14 [])]);(node 4 [(node 15 []);(node 14 [])])]);(param 4);(param 5)])] (node 34 [(param 4);(param 5)]);
  (* coreP *) Rule 5 [(node 21 [(node 1 [(param 0)]);(param 1);(param 2)]);(node 33 [(node 10 []);(node 28 [(param 0);(param 1)]);(node 5 [(node 15 []);(node 4 [(node 15 []);(node 14 [])])]);(node 2 [(param 2)]);(param 3);(param 4)])] (node 34 [(param 3);(param 4)]);
  (* typeI *) Rule 4 [(node 33 [(param 1);(node 26 [(param 0)]);(node 15 []);(node 2 [(param 0)]);(param 2);(param 3)])] (node 34 [(param 2);(param 3)]);
  (* typeK *) Rule 5 [(node 33 [(param 2);(node 27 [(param 0);(param 1)]);(node 17 []);(node 2 [(param 0)]);(param 3);(param 4)])] (node 34 [(param 3);(param 4)]);
  (* typeS *) Rule 7 [(node 31 [(param 0);(param 1);(param 2);(param 4)]);(node 33 [(param 3);(param 4);(node 4 [(node 4 [(node 17 []);(node 14 [])]);(node 4 [(node 15 []);(node 14 [])])]);(node 2 [(param 2)]);(param 5);(param 6)])] (node 34 [(param 5);(param 6)]);
  (* exposeP *) Rule 4 [(node 33 [(node 11 []);(node 29 [(param 0);(param 1)]);(node 4 [(node 15 []);(node 14 [])]);(node 2 [(param 1)]);(param 2);(param 3)])] (node 34 [(param 2);(param 3)]);
  (* sortP1 *) Rule 5 [(node 33 [(param 2);(node 25 [(param 0)]);(node 2 [(param 1)]);(node 2 [(node 0 [])]);(param 3);(param 4)])] (node 34 [(param 3);(param 4)]);
  (* sortP2 *) Rule 6 [(node 33 [(param 3);(node 28 [(param 0);(param 1)]);(node 2 [(param 2)]);(node 2 [(node 0 [])]);(param 4);(param 5)])] (node 34 [(param 4);(param 5)]);
  (* sortP3 *) Rule 6 [(node 33 [(param 3);(node 29 [(param 0);(param 1)]);(node 2 [(param 2)]);(node 2 [(node 0 [])]);(param 4);(param 5)])] (node 34 [(param 4);(param 5)]);
  (* sortI *) Rule 5 [(node 33 [(param 2);(node 26 [(param 0)]);(node 2 [(param 1)]);(node 2 [(node 0 [])]);(param 3);(param 4)])] (node 34 [(param 3);(param 4)]);
  (* sortK2p *) Rule 6 [(node 32 [(node 10 []);(node 27 [(param 0);(param 1)]);(param 3)]);(node 33 [(node 0 []);(param 3);(node 2 [(param 2)]);(node 2 [(node 0 [])]);(param 4);(param 5)])] (node 34 [(param 4);(param 5)]);
  (* sortK2l *) Rule 6 [(node 32 [(node 10 []);(node 27 [(param 0);(param 1)]);(param 3)]);(node 33 [(node 10 []);(param 3);(node 2 [(param 2)]);(node 2 [(node 0 [])]);(param 4);(param 5)])] (node 34 [(param 4);(param 5)]);
  (* sortK3 *) Rule 7 [(node 32 [(node 11 []);(node 27 [(param 0);(param 1)]);(param 4)]);(node 33 [(param 3);(param 4);(node 2 [(param 2)]);(node 2 [(node 0 [])]);(param 5);(param 6)])] (node 34 [(param 5);(param 6)]);
  (* sortK4 *) Rule 6 [(node 33 [(param 3);(node 27 [(param 0);(param 1)]);(node 2 [(param 2)]);(node 2 [(node 0 [])]);(param 4);(param 5)])] (node 34 [(param 4);(param 5)]);
  (* sortS *) Rule 10 [(node 31 [(param 0);(param 1);(param 2);(param 6)]);(node 32 [(node 1 [(node 1 [(node 1 [(param 5)])])]);(param 6);(param 7)]);(node 33 [(param 4);(param 7);(node 2 [(param 3)]);(node 2 [(node 0 [])]);(param 8);(param 9)])] (node 34 [(param 8);(param 9)]);
  (* h_universe *) Rule 1 [] (node 35 [(node 2 [(param 0)]);(node 2 [(node 0 [])])]);
  (* h_scheme *) Rule 2 [(node 34 [(param 0);(param 1)])] (node 35 [(param 0);(param 1)]);
  (* h_apply *) Rule 5 [(node 35 [(param 0);(node 5 [(param 2);(param 3)])]);(node 35 [(param 1);(param 2)]);(node 23 [(node 0 []);(param 1);(param 3);(param 4)])] (node 35 [(node 4 [(param 0);(param 1)]);(param 4)]);
  (* h_convert *) Rule 5 [(node 35 [(param 0);(param 1)]);(node 35 [(param 2);(node 2 [(param 4)])]);(node 24 [(param 1);(param 3)]);(node 24 [(param 2);(param 3)])] (node 35 [(param 0);(param 2)]);
  (* h_subject *) Rule 3 [(node 35 [(param 0);(param 2)]);(node 24 [(param 0);(param 1)])] (node 35 [(param 1);(param 2)]);
  (* h_type *) Rule 3 [(node 35 [(param 0);(param 1)]);(node 24 [(param 1);(param 2)])] (node 35 [(param 0);(param 2)])].
