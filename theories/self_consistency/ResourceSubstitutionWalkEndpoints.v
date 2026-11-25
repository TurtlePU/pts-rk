(** Install the proved original-PTS helpers in the joint traversal's actual
    endpoint consumers. Neither computed endpoint Analysis is an input. *)
From Stdlib Require Import Lists.List.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks Preservation.
From PTSrk.NormalizationComplexity Require Import Morphisms.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import ResourceSubstitutionWalkEndpointCore.
Import ListNotations.
Module ResourceSubstitutionWalkEndpoints.
Import CommonCodes Core Structural.
Import ResourceSubstitutionWalkEndpointCore.ResourceSubstitutionWalkEndpointCore.
Definition endpoint_type target arguments := close(type_template target arguments
 (NClosed(W.graph arguments))(NClosed(N.graph arguments)))
 (ltac:(destruct target,arguments;reflexivity)).
Definition parameter_values := [W.LC.family;W.CMP.trace;W.SS.substitution;W.SL.lifting;
 CE.endpoint;SC.generation false;SC.generation true;W.B.num_old;W.IX.old_number 1;W.IX.old_number 2].
Definition parameter_environment := NT.update(NT.update(NT.update(NT.update(NT.update
 (NT.update(NT.update(NT.update(NT.update(NT.update(NT.names [])90 W.LC.family)
 91 W.CMP.trace)92 W.SS.substitution)93 W.SL.lifting)94 CE.endpoint)
 95(SC.generation false))96(SC.generation true))97 W.B.num_old)
 98(W.IX.old_number 1))99(W.IX.old_number 2).
Lemma plug_closed x c t : NT.plug x(NClosed c)t=NT.substitute_named x c t.
Proof. induction t;cbn[NT.plug NT.substitute_named];try rewrite IHt1;try rewrite IHt2;reflexivity. Qed.
Lemma analysis_inline arguments n(e:NT.environment n) :
 NT.evaluate(N.graph_template arguments(NClosed W.CMP.trace))e=
 NT.evaluate(NClosed(N.graph arguments))e.
Proof. destruct arguments;apply NT.evaluate_close. Qed.
Lemma chain_type_hole : CE.type_template(NClosed W.LC.family)
 (N.graph_template false(NClosed W.CMP.trace))=
 NT.plug 100(N.graph_template false(NClosed W.CMP.trace))
 (CE.type_template(NClosed W.LC.family)(NVar 100)).
Proof. reflexivity. Qed.
Lemma chain_type_evaluation : NT.evaluate(CE.type_template(NClosed W.LC.family)
 (N.graph_template false(NClosed W.CMP.trace)))(NT.names [])=Some CE.endpoint_type.
Proof.
 rewrite chain_type_hole,(NT.plug_congruence _ 100 _ (NClosed(N.graph false))(analysis_inline false)).
 rewrite plug_closed;apply NT.close_evaluate.
Qed.
Lemma parameter_spine : NamedBeta.NamedBeta.NamedSpine ε parameters(NT.names [])
 parameter_values parameter_environment.
Proof.
 unfold parameters,parameter_values,parameter_environment.
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=W.LC.family_type).
 - cbn[NT.evaluate];rewrite lift_closed_zero;reflexivity.
 - exact W.LC.family_sorted.
 - eapply NamedBeta.NamedBeta.named_spine_cons with(U:=W.CMP.trace_type).
   + cbn[NT.evaluate];rewrite lift_closed_zero;reflexivity.
   + exact W.CMP.trace_sorted.
   + eapply NamedBeta.NamedBeta.named_spine_cons with(U:=W.SS.substitution_type).
     * cbn[NT.evaluate];rewrite lift_closed_zero;reflexivity.
     * exact W.SS.substitution_sorted.
     * eapply NamedBeta.NamedBeta.named_spine_cons with(U:=W.lifting_type).
       -- rewrite !W.evaluate_update_closed;reflexivity.
       -- exact W.SL.lifting_sorted.
       -- eapply NamedBeta.NamedBeta.named_spine_cons with(U:=CE.endpoint_type).
          ++ rewrite !W.evaluate_update_closed;apply chain_type_evaluation.
          ++ exact CE.endpoint_typed.
          ++ eapply NamedBeta.NamedBeta.named_spine_cons with(U:=SC.generation_type false).
             ** rewrite !W.evaluate_update_closed;apply NT.close_evaluate.
             ** exact(SC.generation_typed false).
             ** eapply NamedBeta.NamedBeta.named_spine_cons with(U:=SC.generation_type true).
                --- rewrite !W.evaluate_update_closed;apply NT.close_evaluate.
                --- exact(SC.generation_typed true).
                --- eapply NamedBeta.NamedBeta.named_spine_cons with(U:=W.B.num_old_type).
                    +++ cbn[NT.evaluate];rewrite lift_closed_zero;reflexivity.
                    +++ exact W.B.num_old_typed.
                    +++ eapply NamedBeta.NamedBeta.named_spine_cons with(U:=W.IX.old_number_type 1).
                        *** cbn[NT.evaluate];rewrite lift_closed_zero;reflexivity.
                        *** exact(W.IX.old_number_typed 1).
                        *** eapply NamedBeta.NamedBeta.named_spine_cons with(U:=W.IX.old_number_type 2).
                            ---- cbn[NT.evaluate];rewrite lift_closed_zero;reflexivity.
                            ---- exact(W.IX.old_number_typed 2).
                            ---- constructor.
Qed.
Lemma joint_hole arguments : graph_template arguments(NClosed W.LC.family)
 (NClosed W.CMP.trace)(NClosed W.SS.substitution)(NClosed W.SL.lifting)=
 NT.plug 100(N.graph_template false(NClosed W.CMP.trace))
 (W.graph_template arguments(NClosed W.LC.family)(NVar 100)(NClosed W.CMP.trace)
 (NClosed W.SS.substitution)(NClosed W.SL.lifting)).
Proof. destruct arguments;reflexivity. Qed.
Lemma joint_inline arguments n(e:NT.environment n) :
 NT.evaluate(graph_template arguments(NClosed W.LC.family)(NClosed W.CMP.trace)
 (NClosed W.SS.substitution)(NClosed W.SL.lifting))e=NT.evaluate(NClosed(W.graph arguments))e.
Proof.
 rewrite joint_hole,(NT.plug_congruence _ 100 _ (NClosed(N.graph false))(analysis_inline false)),plug_closed.
 destruct arguments;apply W.graph_inline.
Qed.
Lemma body_holes target arguments : body_type target arguments=
 NT.plug 101(graph_template arguments(NVar 90)(NVar 91)(NVar 92)(NVar 93))
 (NT.plug 102(N.graph_template arguments(NVar 91))
 (type_template target arguments(NVar 101)(NVar 102))).
Proof. destruct target,arguments;reflexivity. Qed.
Lemma type_template_congruence target arguments g g' a a' :
 (forall n(e:NT.environment n),NT.evaluate g e=NT.evaluate g' e)->
 (forall n(e:NT.environment n),NT.evaluate a e=NT.evaluate a' e)->
 forall n(e:NT.environment n),
 NT.evaluate(type_template target arguments g a)e=
 NT.evaluate(type_template target arguments g' a')e.
Proof.
 intros G A n e;destruct target,arguments;
 cbn[type_template inputs W.globals W.indices endpoint_indices choose
   W.C W.BC.C W.E.E npis napps fold_right fold_left List.app map fst snd NT.evaluate];
 rewrite !G,!A;reflexivity.
Qed.
Lemma parameter_type_filling target arguments :
 NT.evaluate(body_type target arguments)parameter_environment=Some(endpoint_type target arguments).
Proof.
 unfold parameter_environment;rewrite !W.evaluate_update_closed.
 match goal with |- NT.evaluate ?t _ = _ =>
  assert(Filled: t=type_template target arguments
   (graph_template arguments(NClosed W.LC.family)(NClosed W.CMP.trace)
    (NClosed W.SS.substitution)(NClosed W.SL.lifting))
   (N.graph_template arguments(NClosed W.CMP.trace)))
   by(destruct target,arguments;reflexivity);
  rewrite Filled
 end.
 rewrite(type_template_congruence target arguments _ _ _ _
  (joint_inline arguments)(analysis_inline arguments)).
 clear Filled;destruct target,arguments;apply NT.close_evaluate.
Qed.
Definition endpoint target arguments := NamedBeta.NamedBeta.apply_spine
 (generic_term target arguments)parameter_values.
Theorem endpoint_typed target arguments : Typed ε(endpoint target arguments)(endpoint_type target arguments).
Proof.
 eapply NamedBeta.NamedBeta.named_spine_application with(fields:=parameters)(e:=NT.names [])
 (F:=generic_type target arguments)(body:=body_type target arguments).
 - exact parameter_spine.
 - destruct target,arguments;apply NT.close_evaluate.
 - apply parameter_type_filling.
 - apply generic_term_typed.
Qed.
(** Sorting is checked with the two families abstract, then original
    substitution installs their actual independently typed inhabitants. *)
Definition open_type target arguments : Term nat 2 := match assemble
 (type_template target arguments(NVar 101)(NVar 102))[102;101]with
 Some t=>t|None=>𝓤 0 end.
Definition open_context := ε & W.graph_type & lift_closed N.graph_type.
Lemma open_type_sorted target arguments : Typed open_context(open_type target arguments)(𝓤 19).
Proof. destruct target,arguments;RkCheck.certify_with 2048. Qed.
Definition filling arguments : Fin 2->closed_term := fin_match(N.graph arguments)
 (fin_match(W.graph arguments)(fun i:Fin 0=>match i with end)).
Lemma filling_typed arguments : TypedSub open_context ε(filling arguments).
Proof.
 intro i;dependent elimination i as[fzero|fsucc i].
 - change(Typed ε(N.graph arguments)(replace(filling arguments)(lift_closed N.graph_type))).
   rewrite replace_lift_closed,lift_closed_zero;apply N.graph_sorted.
 - dependent elimination i as[fzero|fsucc i];[|dependent elimination i].
   change(Typed ε(W.graph arguments)(replace(filling arguments)(lift_closed W.graph_type))).
   rewrite replace_lift_closed,lift_closed_zero;apply W.graph_sorted.
Qed.
Definition filled_environment arguments := NT.update(NT.update(NT.names [])101(W.graph arguments))102(N.graph arguments).
Lemma filling_environment arguments x : filled_environment arguments x=
 option_map(replace(filling arguments))(NT.names[102;101]x).
Proof.
 unfold filled_environment,NT.update,NT.names;cbn[lookup].
 destruct(PeanoNat.Nat.eqb x 102),(PeanoNat.Nat.eqb x 101);reflexivity.
Qed.
Lemma fill_type target arguments : replace(filling arguments)(open_type target arguments)=endpoint_type target arguments.
Proof.
 assert(A:NT.evaluate(type_template target arguments(NVar 101)(NVar 102))(NT.names[102;101])=
 Some(open_type target arguments))by(destruct target,arguments;reflexivity).
 pose proof(NT.evaluate_replace(type_template target arguments(NVar 101)(NVar 102))
 _ _(filling arguments)(NT.names[102;101])
 (filled_environment arguments)(filling_environment arguments))as H.
 assert(F:NT.evaluate(type_template target arguments(NVar 101)(NVar 102))(filled_environment arguments)=
 Some(endpoint_type target arguments)).
 { unfold filled_environment;rewrite !W.evaluate_update_closed;destruct target,arguments;apply NT.close_evaluate. }
 exact(f_equal(fun t=>match t with Some t=>t|None=>𝓤 0 end)
  (eq_trans(eq_sym(f_equal(option_map(replace(filling arguments)))A))
   (eq_trans(eq_sym H)F))).
Qed.
Theorem endpoint_type_sorted target arguments : Typed ε(endpoint_type target arguments)(𝓤 19).
Proof.
 pose proof(typing_replace _ _ _(open_type_sorted target arguments)_ ε(filling arguments)(filling_typed arguments))as H.
 now rewrite fill_type in H.
Qed.
End ResourceSubstitutionWalkEndpoints.
Print Assumptions ResourceSubstitutionWalkEndpoints.endpoint_type_sorted.
Print Assumptions ResourceSubstitutionWalkEndpoints.endpoint_typed.
