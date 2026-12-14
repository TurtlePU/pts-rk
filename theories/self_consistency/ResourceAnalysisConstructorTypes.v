(** Typed constructors of the independent six-rule native graph. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks Preservation.
From PTSrk.NormalizationComplexity Require Import Morphisms.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import ResourceAnalysisNative.
Import ListNotations.
Module ResourceAnalysisConstructorTypes.
Import CommonCodes Core Structural ResourceAnalysisNative.ResourceAnalysisNative.
Definition type_template r := npis([(0,C)]++args_from(NVar 90)
 (NApp(NVar 91)(NVar 0))(NApp(NVar 92)(NVar 0))r)
 (conclusion(NApp(NVar 91)(NVar 0))(NApp(NVar 92)(NVar 0))r).
Definition open_type r : Term nat 3 := match assemble(type_template r)[92;91;90]with
 |Some t=>t|None=>𝓤 0 end.
Definition open_context := ε & CMP.trace_type & lift_closed graph_type & lift_closed graph_type.
Definition filling : Fin 3->closed_term := fin_match(graph true)
 (fin_match(graph false)(fin_match CMP.trace(fun i:Fin 0=>match i with end))).
Lemma filling_typed : TypedSub open_context ε filling.
Proof.
 intro i;dependent elimination i as[fzero|fsucc i].
 - change(Typed ε(graph true)(replace filling(lift_closed graph_type))).
   rewrite replace_lift_closed,lift_closed_zero;apply graph_sorted.
 - dependent elimination i as[fzero|fsucc i].
   + change(Typed ε(graph false)(replace filling(lift_closed graph_type))).
     rewrite replace_lift_closed,lift_closed_zero;apply graph_sorted.
   + dependent elimination i as[fzero|fsucc i];[|dependent elimination i].
     change(Typed ε CMP.trace(replace filling(lift_closed CMP.trace_type))).
     rewrite replace_lift_closed,lift_closed_zero;apply CMP.trace_sorted.
Qed.
Lemma open_type_sorted r : Typed open_context(open_type r)(𝓤(constructor_rank r)).
Proof. destruct r;RkCheck.certify_with 2048. Qed.
Definition filled_environment := NT.update(NT.update(NT.update(NT.names [])90(lift_closed CMP.trace))
 91(lift_closed(graph false)))92(lift_closed(graph true)).
Lemma filling_environment x : filled_environment x =
 option_map(replace filling)(NT.names[92;91;90]x).
Proof.
 unfold filled_environment,NT.update,NT.names;cbn[lookup].
 rewrite !lift_closed_zero.
 destruct(Nat.eqb x 92), (Nat.eqb x 91), (Nat.eqb x 90);reflexivity.
Qed.
Lemma type_filling r : replace filling(open_type r)=constructor_type r.
Proof.
 assert(E:NT.evaluate(type_template r)filled_environment=Some(replace filling(open_type r))).
 { rewrite(NT.evaluate_replace _ _ _ filling (NT.names[92;91;90])filled_environment filling_environment).
   destruct r;reflexivity. }
 assert(F:NT.evaluate(type_template r)filled_environment=Some(constructor_type r)).
 { unfold filled_environment;rewrite <-!NT.evaluate_substitute_named.
   destruct r;apply NT.close_evaluate. }
 exact(f_equal(fun t=>match t with Some t=>t|None=>𝓤 0 end)(eq_trans(eq_sym E)F)).
Qed.
Theorem constructor_type_sorted r : Typed ε(constructor_type r)(𝓤(constructor_rank r)).
Proof.
 pose proof(typing_replace _ _ _(open_type_sorted r) _ ε filling filling_typed)as H.
 exact(eq_rect _ (fun t=>Typed ε t(𝓤(constructor_rank r))) H _ (type_filling r)).
Qed.
End ResourceAnalysisConstructorTypes.
Print Assumptions ResourceAnalysisConstructorTypes.constructor_type_sorted.
