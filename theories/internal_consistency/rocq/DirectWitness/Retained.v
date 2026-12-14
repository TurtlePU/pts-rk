(** Source-sensitive application on first-order codes. A suspension stores
    the literal body and operand. The source decoding in Delayed.v gives it
    the meaning of original capture-avoiding substitution. All proof
    constructors are abstracted inside each Church packet. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRCheck.
From PTSrk.SelfConsistency Require Import HeadConversionCheck.
From DirectWitness Require Import Run Machine.
Import CommonCodes Core ListNotations.
Local Abbreviation v := NVar.
Local Abbreviation C := Run.C.
Local Abbreviation node := Run.nodeN.
Definition tag i := NClosed (Run.quote (num i)).
Definition un i x := node (tag i) x.
Definition bin i a b := un i (node a b).
Definition prod := bin 0.
Definition abs := bin 1.
Definition ap := bin 2.
Definition cut := bin 3.
Definition ext := bin 4.
Definition sort := un 5.

Definition three := nArrow C (nArrow C (nArrow C (NSort 1))).
Definition up n := node (NClosed Run.empty) n.
Definition ty n env s t := napps (v 20) [node n env;s;t].
Definition edge n s t := napps (v 21) [n;s;t].
Definition fields (ids:list nat) := map (fun i=>(i,C)) ids.
Definition rule ids ps q := npis (fields ids) (fold_right nArrow q ps).
Definition basis := v 59.
Definition member x xs := napps (v 30) [x;xs].
Definition ty_key n env s t := un 6 (node (node n env) (node s t)).
Definition eq_key n s t := un 7 (node n (node s t)).
Definition index i := un 8 (tag i).
Definition laws := [
  (20,three); (21,three);
  (22,rule [0;1;2] [edge (v 0) (v 1) (v 2)] (edge (v 0) (v 2) (v 1)));
  (23,rule [0;1;2;3] [edge (v 0) (v 1) (v 2);edge (v 0) (v 2) (v 3)] (edge (v 0) (v 1) (v 3)));
  (24,rule [0;1;2;3] [edge (v 0) (v 2) (v 3)]
      (edge (v 0) (ap (v 1) (v 2)) (ap (v 1) (v 3))));
  (25,rule [0;1;2;3] [edge (v 0) (v 1) (v 2)]
      (edge (v 0) (ap (v 1) (v 3)) (ap (v 2) (v 3))));
  (26,rule [0;1;2;3] [] (edge (v 0) (ap (abs (v 1) (v 2)) (v 3)) (cut (v 2) (v 3))));
  (27,rule [5;0;1;2;3;4] [ty (v 5) (v 0) (v 3) (prod (v 1) (v 2));ty (v 5) (v 0) (v 4) (v 1)]
      (ty (v 5) (v 0) (ap (v 3) (v 4)) (cut (v 2) (v 4))));
  (28,rule [5;0;1;2;3;4] [ty (up (v 5)) (ext (v 0) (v 1)) (v 2) (sort (v 3));ty (v 5) (v 0) (v 4) (v 1)]
      (ty (v 5) (v 0) (cut (v 2) (v 4)) (sort (v 3))));
  (29,rule [0;1;2;3;4;5] [ty (v 0) (v 1) (v 2) (v 3);ty (v 0) (v 1) (v 4) (sort (v 5));edge (v 0) (v 3) (v 4)]
      (ty (v 0) (v 1) (v 2) (v 4)));
  (30,nArrow C (nArrow C (NSort 1)));
  (31,rule [0;1] [] (member (v 0) (node (v 0) (v 1))));
  (32,rule [0;1;2] [member (v 0) (v 2)] (member (v 0) (node (v 1) (v 2))));
  (33,rule [0;1;2;3] [member (ty_key (v 0) (v 1) (v 2) (v 3)) basis] (ty (v 0) (v 1) (v 2) (v 3)));
  (34,rule [0;1;2] [member (eq_key (v 0) (v 1) (v 2)) basis] (edge (v 0) (v 1) (v 2)));
  (35,rule [0;1] [] (edge (v 0) (v 1) (v 1)));
  (36,rule [0;1] [] (edge (v 0) (cut (index 0) (v 1)) (v 1)))].
Definition methods := map (fun fld=>v (fst fld)) laws.
Definition answer := [(40,NSort 1)].
Definition data env n old new T := [(51,ty n env old T);(52,ty n env new T);(53,edge n old new)].
Definition arg env n old new T := npis (laws ++ answer)
 (nArrow (npis (data env n old new T) (v 40)) (v 40)).
Definition operator_data env n f f' A B := [(50,C);
 (54,ty n env f (prod A B));(55,ty n env f' (prod A B));(56,edge n f f');
 (57,ty (up n) (ext env A) B (sort (v 50)))].
Definition operator env n f f' A B := npis (laws ++ answer)
 (nArrow (npis (operator_data env n f f' A B) (v 40)) (v 40)).
Definition n := v 60. Definition env := v 61.
Definition A := v 62. Definition B := v 63.
Definition f := v 64. Definition f' := v 65. Definition u := v 66. Definition w := v 67.
Definition coords := [59;60;61;62;63;64;65;66;67].
Definition op := operator env n f f' A B.
Definition operand := arg env n u w A.
Definition group := fields coords ++ [(70,op);(71,operand)].
Definition old := ap f u. Definition new := ap f' w.
Definition original := cut B u. Definition fresh := cut B w.
Definition out := arg env n old new original.
Definition call i xs := napps (v i) xs.
Definition right head e := call 24 [n;head;u;w;e].
Definition beta x := call 26 [n;A;B;x].
Definition head := abs A B.
Definition rev x y e := call 22 [n;x;y;e].
Definition trans x y z e d := call 23 [n;x;y;z;e;d].
Definition comparison :=
 trans fresh (ap head w) original (rev (ap head w) fresh (beta w))
 (trans (ap head w) (ap head u) original
    (rev (ap head u) (ap head w) (right head (v 53))) (beta u)).
Definition old_row := call 27 [n;env;A;B;f;u;v 54;v 51].
Definition principal := call 27 [n;env;A;B;f';w;v 55;v 52].
Definition formed := call 28 [n;env;A;B;v 50;u;v 57;v 51].
Definition converted := call 29 [n;env;new;fresh;original;v 50;principal;formed;comparison].
Definition forward := trans old (ap f' u) new
   (call 25 [n;f;f';u;v 56]) (right f' (v 53)).
Definition select := nlams (operator_data env n f f' A B)
 (call 71 (methods ++ [v 40;nlams (data env n u w A) (call 72 [old_row;converted;forward])])).
Definition step := close (nlams (group ++ laws ++ answer ++ [(72,npis (data env n old new original) (v 40))])
 (call 70 (methods ++ [v 40;select]))) eq_refl.
Definition step_type := close (npis group out) eq_refl.
Definition outside := [(73,C);(74,C);(75,C);(76,operator env n (v 74) (v 75) original (v 73))].
Definition twice := close (nlams (group ++ outside)
 (napps (NClosed step) [basis;n;env;original;v 73;v 74;v 75;old;new;v 76;
   napps (NClosed step) (map v (coords ++ [70;71]))])) eq_refl.
Definition twice_type := close (npis (group ++ outside)
 (arg env n (ap (v 74) old) (ap (v 75) new) (cut (v 73) old))) eq_refl.
Ltac check_term :=
 eapply (HeadConversionCheck.infer_from_sorted 512); [constructor|
   eapply (HeadConversionCheck.infer_sound 512); [constructor|vm_compute; reflexivity]
   |vm_compute; reflexivity].
Theorem step_typed : Typed ε step step_type. Proof. check_term. Qed.
Theorem twice_typed : Typed ε twice twice_type. Proof. check_term. Qed.

Definition fibre := close (nlams (fields [59;60;61;62;63]) (NLam 64 C (arg env n A (v 64) B))) eq_refl.
Definition fibre_type := close (npis (fields [59;60;61;62;63]) (nArrow C (NSort 4))) eq_refl.
Theorem fibre_typed : Typed ε fibre fibre_type. Proof. check_term. Qed.
Print Assumptions step_typed.
Print Assumptions twice_typed.
Print Assumptions fibre_typed.
