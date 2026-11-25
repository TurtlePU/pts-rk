(** Literal residual wiring for native two-occurrence analysis.
    All four comparison outputs remain actual programs.  This module gives
    conjunction rules only; the source graph supplies its canonicality guards,
    and a diagonal driver must supply the two missing self-comparison facts. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel
  DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import ResourceResidualTransport.
Import ListNotations.
Module ResourceDuplicateResidual.
Import CommonCodes Core Structural.
Import ResourceResidualTransport.ResourceResidualTransport.

(** Slots: head type, A, B, child1, compare(T,A), child2, compare(U,B),
    compare(A,A), compare(B,B).  Self-comparisons are not replaced by true. *)
Definition input_formula :=
 Join (Join (Join (Slot 0) (Join (Join (Slot 1) (Slot 7)) Yes))
   (Join (Join (Slot 2) (Slot 8)) Yes))
  (Join (Join (Slot 3) (Slot 4)) (Join (Join (Slot 5) (Slot 6)) Yes)).
Definition output_formula :=
 Join (Join (Slot 0) (Join (Join (Slot 3) (Slot 4)) Yes))
  (Join (Join (Slot 5) (Slot 6)) Yes).
Definition Input h a b p ta q ub aa bb :=
 E.Both (E.Both (E.Both h (E.Both (E.Both a aa) E.True))
   (E.Both (E.Both b bb) E.True))
  (E.Both (E.Both p ta) (E.Both (E.Both q ub) E.True)).
Definition Output h p ta q ub :=
 E.Both (E.Both h (E.Both (E.Both p ta) E.True))
  (E.Both (E.Both q ub) E.True).
Lemma input_layout : expression input_formula =
 Input (NVar 20) (NVar 21) (NVar 22) (NVar 23) (NVar 24)
  (NVar 25) (NVar 26) (NVar 27) (NVar 28).
Proof. reflexivity. Qed.
Lemma output_layout : expression output_formula =
 Output (NVar 20) (NVar 23) (NVar 24) (NVar 25) (NVar 26).
Proof. reflexivity. Qed.

Definition boolean_fields := map (fun i => (i,V.B)) (seq 0 9) ++
 map (fun i => (10+i,V.Can (NVar i))) (seq 0 9).
Definition forward_boolean_type := close (npis boolean_fields
 (nArrow (V.Holds (boolean input_formula))
   (V.Holds (boolean output_formula)))) eq_refl.
Definition forward_boolean := close (nlams (boolean_fields ++
 [(99,V.Holds (boolean input_formula))])
 (rebuild input_formula output_formula (NVar 99))) eq_refl.
Theorem forward_boolean_type_sorted : Typed ε forward_boolean_type (𝓤 4).
Proof. RkCheck.certify_with 4096. Qed.
Theorem forward_boolean_typed : Typed ε forward_boolean forward_boolean_type.
Proof. RkCheck.certify_with 8192. Qed.

Definition head_boolean_type := close (npis boolean_fields
 (nArrow (V.Holds (boolean output_formula)) (V.Holds (NVar 0)))) eq_refl.
Definition head_boolean := close (nlams (boolean_fields ++
 [(99,V.Holds (boolean output_formula))])
 (project 0 output_formula (NVar 99))) eq_refl.
Theorem head_boolean_type_sorted : Typed ε head_boolean_type (𝓤 4).
Proof. RkCheck.certify_with 4096. Qed.
Theorem head_boolean_typed : Typed ε head_boolean head_boolean_type.
Proof. RkCheck.certify_with 4096. Qed.

(** Plain conjunction introduction with four separately proved components.
    These are NOT admission fields of the eventual duplication driver. *)
Definition missing_fields := map (fun i => (40+i,V.Holds (NVar i))) [1;2;7;8].
Fixpoint rebuild_components from to h := match to with
 | Slot i => if contains i from then project i from h else NVar (40+i)
 | Yes => NClosed top_proof
 | Join a b => napps (NClosed V.intro)
   [boolean a;canonical a;boolean b;canonical b;
    rebuild_components from a h;rebuild_components from b h]
 end.
Definition reassemble_boolean_type := close (npis (boolean_fields ++ missing_fields)
 (nArrow (V.Holds (boolean output_formula))
   (V.Holds (boolean input_formula)))) eq_refl.
Definition reassemble_boolean := close (nlams (boolean_fields ++ missing_fields ++
 [(99,V.Holds (boolean output_formula))])
 (rebuild_components output_formula input_formula (NVar 99))) eq_refl.
Theorem reassemble_boolean_type_sorted : Typed ε reassemble_boolean_type (𝓤 4).
Proof. RkCheck.certify_with 4096. Qed.
Theorem reassemble_boolean_typed : Typed ε reassemble_boolean reassemble_boolean_type.
Proof. RkCheck.certify_with 8192. Qed.

(** The guards concern the actual evaluator outputs.  No old expression Gen4
    premise is needed; native Analysis/Trace/type-checker consumers supply them. *)
Definition program_fields := map (fun i => (20+i,E.E)) (seq 0 9) ++
 map (fun i => (30+i,V.Can (E.Eval (NVar (20+i))))) (seq 0 9).
Definition observations := map (fun i => E.Eval (NVar (20+i))) (seq 0 9) ++
 map (fun i => NVar (30+i)) (seq 0 9).
Definition forward_type := close (npis program_fields
 (nArrow (E.Valid (expression input_formula))
   (E.Valid (expression output_formula)))) eq_refl.
Definition forward := close (nlams program_fields
 (napps (NClosed forward_boolean) observations)) eq_refl.
Theorem forward_type_sorted : Typed ε forward_type (𝓤 4).
Proof. RkCheck.certify_with 4096. Qed.
Theorem forward_typed : Typed ε forward forward_type.
Proof. RkCheck.certify_with 8192. Qed.

Definition head_type := close (npis program_fields
 (nArrow (E.Valid (expression output_formula)) (E.Valid (NVar 20)))) eq_refl.
Definition head := close (nlams program_fields
 (napps (NClosed head_boolean) observations)) eq_refl.
Theorem head_type_sorted : Typed ε head_type (𝓤 4).
Proof. RkCheck.certify_with 4096. Qed.
Theorem head_typed : Typed ε head head_type.
Proof. RkCheck.certify_with 4096. Qed.

Definition program_components := map (fun i => (40+i,E.Valid (NVar (20+i)))) [1;2;7;8].
Definition reassemble_type := close (npis (program_fields ++ program_components)
 (nArrow (E.Valid (expression output_formula))
   (E.Valid (expression input_formula)))) eq_refl.
Definition reassemble := close (nlams (program_fields ++ program_components)
 (napps (NClosed reassemble_boolean)
  (observations ++ map (fun i => NVar (40+i)) [1;2;7;8]))) eq_refl.
Theorem reassemble_type_sorted : Typed ε reassemble_type (𝓤 4).
Proof. RkCheck.certify_with 4096. Qed.
Theorem reassemble_typed : Typed ε reassemble reassemble_type.
Proof. RkCheck.certify_with 8192. Qed.
End ResourceDuplicateResidual.
Print Assumptions ResourceDuplicateResidual.forward_typed.
Print Assumptions ResourceDuplicateResidual.head_typed.
Print Assumptions ResourceDuplicateResidual.reassemble_typed.
