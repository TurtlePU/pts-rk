(** Actual original-PTS constructors of the joint traversal graph.  The
    operation families are checked abstractly and then filled by ORIGINAL
    simultaneous substitution with their independently proved programs. *)
From Stdlib Require Import Lists.List.
From Equations Require Import Equations.
From PTSrk.NormalizationComplexity Require Import Morphisms.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks Preservation.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel
 DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import ResourceSubstitutionWalk ResourceSubstitutionWalkConstructorCore SortedLambdaCheck.
Import ListNotations.
Module ResourceSubstitutionWalkConstructors.
Import CommonCodes Core Structural ResourceSubstitutionWalk.ResourceSubstitutionWalk.
Import ResourceSubstitutionWalkConstructorCore.ResourceSubstitutionWalkConstructorCore.
Lemma type_substituted r :
 NT.substitute_named 90 LC.family(NT.substitute_named 91(N.graph false)
 (NT.substitute_named 92 CMP.trace(NT.substitute_named 93 SS.substitution
 (NT.substitute_named 94 SL.lifting(type_template(NVar 90)(NVar 91)(NVar 92)(NVar 93)(NVar 94)r)))))=
 type_template(NClosed LC.family)(NClosed(N.graph false))(NClosed CMP.trace)
 (NClosed SS.substitution)(NClosed SL.lifting)r.
Proof. destruct r;reflexivity. Qed.
Lemma ctor_substituted r :
 NT.substitute_named 90 LC.family(NT.substitute_named 91(N.graph false)
 (NT.substitute_named 92 CMP.trace(NT.substitute_named 93 SS.substitution
 (NT.substitute_named 94 SL.lifting(ctor_template(NVar 90)(NVar 91)(NVar 92)(NVar 93)(NVar 94)r)))))=
 ctor_template(NClosed LC.family)(NClosed(N.graph false))(NClosed CMP.trace)
 (NClosed SS.substitution)(NClosed SL.lifting)r.
Proof. destruct r;reflexivity. Qed.
Lemma filled_type r : NT.evaluate
 (type_template(NVar 90)(NVar 91)(NVar 92)(NVar 93)(NVar 94)r)filled_environment=
 Some(constructor_type r).
Proof.
 unfold filled_environment;rewrite !evaluate_update_closed.
 rewrite type_substituted,type_holes.
 rewrite(NT.plug_congruence _ 95 _ (NClosed(graph false))(graph_inline false)).
 rewrite plug_closed,NT.evaluate_substitute_named.
 rewrite(NT.plug_congruence _ 96 _ (NClosed(graph true))(graph_inline true)).
 rewrite plug_closed,<-NT.evaluate_substitute_named.
 destruct r;apply NT.close_evaluate.
Qed.
Lemma filled_constructor r : NT.evaluate
 (ctor_template(NVar 90)(NVar 91)(NVar 92)(NVar 93)(NVar 94)r)filled_environment=
 Some(constructor r).
Proof.
 unfold filled_environment;rewrite !evaluate_update_closed.
 rewrite ctor_substituted,ctor_holes.
 rewrite(NT.plug_congruence _ 95 _ (NClosed(graph false))(graph_inline false)).
 rewrite plug_closed,NT.evaluate_substitute_named.
 rewrite(NT.plug_congruence _ 96 _ (NClosed(graph true))(graph_inline true)).
 rewrite plug_closed,<-NT.evaluate_substitute_named.
 destruct r;apply NT.close_evaluate.
Qed.
Lemma fill_type r : replace filling(open_type r)=constructor_type r.
Proof.
 assert(A:NT.evaluate(type_template(NVar 90)(NVar 91)(NVar 92)(NVar 93)(NVar 94)r)
 (NT.names open_names)=Some(open_type r))by(destruct r;reflexivity).
 pose proof(NT.evaluate_replace (type_template(NVar 90)(NVar 91)(NVar 92)(NVar 93)(NVar 94)r)
 _ _ filling(NT.names open_names)filled_environment filling_environment)as H.
 exact(f_equal(fun t=>match t with Some t=>t|None=>𝓤 0 end)
 (eq_trans(eq_sym(f_equal(option_map(replace filling))A))
 (eq_trans(eq_sym H)(filled_type r)))).
Qed.
Lemma fill_constructor r : replace filling(open_constructor r)=constructor r.
Proof.
 assert(A:NT.evaluate(ctor_template(NVar 90)(NVar 91)(NVar 92)(NVar 93)(NVar 94)r)
 (NT.names open_names)=Some(open_constructor r))by(destruct r;reflexivity).
 pose proof(NT.evaluate_replace (ctor_template(NVar 90)(NVar 91)(NVar 92)(NVar 93)(NVar 94)r)
 _ _ filling(NT.names open_names)filled_environment filling_environment)as H.
 exact(f_equal(fun t=>match t with Some t=>t|None=>𝓤 0 end)
 (eq_trans(eq_sym(f_equal(option_map(replace filling))A))
 (eq_trans(eq_sym H)(filled_constructor r)))).
Qed.
Theorem constructor_type_sorted r : Typed ε(constructor_type r)(𝓤(constructor_rank r)).
Proof.
 pose proof(typing_replace _ _ _(open_type_sorted r)_ ε filling filling_typed)as H.
 now rewrite fill_type in H.
Qed.
Theorem constructor_typed r : Typed ε(constructor r)(constructor_type r).
Proof.
 pose proof(typing_replace _ _ _(open_constructor_typed r)_ ε filling filling_typed)as H.
 now rewrite fill_constructor,fill_type in H.
Qed.
End ResourceSubstitutionWalkConstructors.
Print Assumptions ResourceSubstitutionWalkConstructors.constructor_type_sorted.
Print Assumptions ResourceSubstitutionWalkConstructors.constructor_typed.
