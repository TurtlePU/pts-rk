(** Construct an arbitrary-cutoff substitution before the paid passes.
    The input scopes may be read from unrelated observers. Its value is
    bounded by the data used to start the passes. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions
 ArithmeticDomainSyntax ArithmeticSuccessorDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticOriginalModelExistence ArithmeticModelCarrier ArithmeticScopeCarrier
 ArithmeticScopeModelRecovery ArithmeticSubstitutionModelRecovery ArithmeticExistingRawSubstitution ArithmeticSubstitutionScope ArithmeticTermTowerBounds
 ArithmeticProjectedInputPrice ArithmeticFusedZeroBinderPrice ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection.
Module ArithmeticProjectedRawInput.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation low:=ArithmeticSubstitutionModelRecovery.syntax_limit.
Local Abbreviation raw B:=(it 153 B).
Local Abbreviation cap B:=(ArithmeticScopeCarrier.scope_limit (raw B)).
Definition scoped G n t:Type:={ W:term & {R:term & (derives G (model W R (Succ W)) * derives G (fact R (Succ W) Scope [n;t]))%type}}.
Definition scoped_up G n t J g (m:ext G J g) (S0:scoped G n t):scoped J (rn g n)(rn g t).
Proof. destruct S0 as [W [R [M H]]];exists (rn g W),(rn g R);split;[pose proof (m _ M) as z;rewrite model_rename in z;exact z|pose proof (m _ H) as z;rewrite fact_rename in z;exact z]. Defined.
Definition fresh G W X (use:forall J f R,ext G J f->derives J (model (rn f W) R (Succ(rn f W)))->derives J (rename_formula f X)):derives G X.
Proof. eapply ex_elim;[exact (ArithmeticOriginalModelExistence.exists_model G W (Succ W))|];eapply (use _ S (Var 0));[apply ArithmeticSourceModelWitnesses.under_binder|eapply and_right;apply here]. Qed.
Definition small G W R n t B (M:derives G (model W R (Succ W))) (H:scoped G n t) (D:derives G (Le n (Succ B))) (T:derives G (Le t (Succ B)))
 (room:derives G (Le (low B) W)):derives G (fact R (Succ W) Scope [n;t]).
Proof. destruct H as [A [L [ml st]]];exact (ArithmeticScopeModelRecovery.from_fields G A L W R (Succ B) n t ml M room st D T). Qed.
Theorem low_cost G B:derives G (Le (low B)(raw B)).
Proof. eapply transitive;[apply (ArithmeticFusedZeroBinderPrice.one _ _ ArithmeticSubstitutionModelRecovery.syntax_limit_subst eq_refl);apply reflexive|
 apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia]. Qed.
Definition selected G B R S n k x t (M:derives G (model (raw B) R (Succ(raw B)))) (N:derives G (model (low B) S (Succ(low B))))
 (A:scoped G n x) (F:scoped G (Succ n) t) (K:derives G (Le k n)) (NN:derives G (Le n B)) (XX:derives G (Le x B)) (TT:derives G (Le t B)):
 derives G (ArithmeticExistingRawSubstitution.result (raw B) R k x t).
Proof.
 eapply ArithmeticExistingRawSubstitution.construct;[exact N|exact M|apply ArithmeticProjectedInputPrice.raw_cost,reflexive| | |exact K].
 - eapply small;[exact N|exact A|apply successor_right,NN|apply successor_right,XX|apply reflexive].
 - eapply small;[exact N|exact F|apply ArithmeticSuccessorDeductions.successor_monotone,NN|apply successor_right,TT|apply reflexive].
Qed.
Definition choose G B R n k x t (M:derives G (model (raw B) R (Succ(raw B))))
 (A:scoped G n x) (F:scoped G (Succ n) t) (K:derives G (Le k n)) (NN:derives G (Le n B)) (XX:derives G (Le x B)) (TT:derives G (Le t B)):
 derives G (ArithmeticExistingRawSubstitution.result (raw B) R k x t).
Proof.
 eapply (fresh G (low B));intros J g S m ms;rewrite ArithmeticExistingRawSubstitution.result_rename,ArithmeticTermTowerBounds.iterate_rename.
 rewrite ArithmeticSubstitutionModelRecovery.syntax_limit_rename in ms;pose proof (m _ M) as mm;rewrite model_rename,ArithmeticTermTowerBounds.iterate_rename in mm.
 eapply selected;[exact mm|exact ms|exact (scoped_up _ _ _ _ _ m A)|exact (scoped_up _ _ _ _ _ m F)|exact (m _ K)|exact (m _ NN)|exact (m _ XX)|exact (m _ TT)].
Qed.
Definition finish G B R S n k x t y (M:derives G (model (raw B) R (Succ(raw B)))) (N:derives G (model (cap B) S (Succ(cap B))))
 (A:scoped G n x) (F:scoped G (Succ n) t) (K:derives G (Le k n)) (NN:derives G (Le n B)) (XX:derives G (Le x B)) (TT:derives G (Le t B))
 (H:derives G (fact R (Succ(raw B)) Substitute [k;x;t;y])):derives G (fact S (Succ(cap B)) Scope [n;y]).
Proof.
 eapply (ArithmeticSubstitutionScope.scope_substitute G (raw B)(cap B) R S n k x t y);[apply reflexive|exact M|exact N|exact K| | |exact H].
 - eapply small;[exact M|exact F|apply ArithmeticSuccessorDeductions.successor_monotone,NN|apply successor_right,TT|apply low_cost].
 - eapply small;[exact N|exact A|apply successor_right,NN|apply successor_right,XX|eapply transitive;[apply low_cost|apply ArithmeticScopeCarrier.carrier_bound,reflexive]].
Qed.
Record value G B n k x t y:=Value {table:term; original:derives G (model (raw B) table (Succ(raw B)));
 raw_value:derives G (fact table (Succ(raw B)) Substitute [k;x;t;y]); scope:scoped G n y; bound:derives G (Le y (raw B))}.
Local Ltac transport_scope m A:=exact (scoped_up _ _ _ _ _ m A).
Local Ltac model_at m M:=let v:=fresh in pose proof (m _ M) as v;rewrite model_rename,?ArithmeticScopeCarrier.scope_limit_rename,?ArithmeticTermTowerBounds.iterate_rename in v;exact v.
Definition at_tables G B R S0 n k x t X (M:derives G (model (raw B) R (Succ(raw B)))) (N:derives G (model (cap B) S0 (Succ(cap B))))
 (A:scoped G n x) (F:scoped G (Succ n) t) (K:derives G (Le k n)) (NN:derives G (Le n B)) (XX:derives G (Le x B)) (TT:derives G (Le t B))
 (go:forall J g y,ext G J g->value J (rn g B)(rn g n)(rn g k)(rn g x)(rn g t) y->derives J (rename_formula g X)):derives G X.
Proof.
 eapply ex_elim;[exact (choose _ _ _ _ _ _ _ M A F K NN XX TT)|].
 match goal with |-derives (?V::?L) _=>pose (m:=ArithmeticSourceModelWitnesses.under_binder G V);pose proof (here L V) as Y end.
 eapply (go _ S (Var 0) m).
 pose proof (and_right _ _ _ Y) as yy;pose proof (and_left _ _ _ Y) as bb.
 unfold shift_term in yy,bb;rewrite ArithmeticTermTowerBounds.iterate_rename in yy,bb.
 refine (Value _ _ _ _ _ _ _ (rn S R) _ yy _ bb);[model_at m M|exists (cap (rn S B)),(rn S S0);split;[model_at m N|]].
 eapply (finish _ (rn S B)(rn S R)(rn S S0)(rn S n)(rn S k)(rn S x)(rn S t)(Var 0));
 [model_at m M|model_at m N|transport_scope m A|transport_scope m F|exact (m _ K)|exact (m _ NN)|exact (m _ XX)|exact (m _ TT)|exact yy].
Qed.
Definition at_raw G B R n k x t X (M:derives G (model (raw B) R (Succ(raw B))))
 (A:scoped G n x) (F:scoped G (Succ n) t) (K:derives G (Le k n)) (NN:derives G (Le n B)) (XX:derives G (Le x B)) (TT:derives G (Le t B))
 (go:forall J g y,ext G J g->value J (rn g B)(rn g n)(rn g k)(rn g x)(rn g t) y->derives J (rename_formula g X)):derives G X.
Proof.
 eapply (fresh G (cap B));intros J g S0 m ms;rewrite ArithmeticScopeCarrier.scope_limit_rename,ArithmeticTermTowerBounds.iterate_rename in ms.
 eapply (at_tables J (rn g B)(rn g R) S0 (rn g n)(rn g k)(rn g x)(rn g t));[model_at m M|exact ms|transport_scope m A|transport_scope m F|exact (m _ K)|exact (m _ NN)|exact (m _ XX)|exact (m _ TT)|].
 intros L h y mh V;rewrite ArithmeticDomainSyntax.rename_formula_comp;repeat rewrite ArithmeticEquality.rename_term_comp in V.
 exact (go _ _ y (ArithmeticSourceStageSelection.compose _ _ _ _ _ m mh) V).
Qed.
Theorem observe G B n k x t X (A:scoped G n x) (F:scoped G (Succ n) t) (K:derives G (Le k n)) (NN:derives G (Le n B)) (XX:derives G (Le x B)) (TT:derives G (Le t B))
 (go:forall J g y,ext G J g->value J (rn g B)(rn g n)(rn g k)(rn g x)(rn g t) y->derives J (rename_formula g X)):derives G X.
Proof.
 eapply (fresh G (raw B));intros J g R m mr;rewrite ArithmeticTermTowerBounds.iterate_rename in mr.
 eapply (at_raw J (rn g B) R (rn g n)(rn g k)(rn g x)(rn g t));[exact mr|transport_scope m A|transport_scope m F|exact (m _ K)|exact (m _ NN)|exact (m _ XX)|exact (m _ TT)|].
 intros L h y mh V;rewrite ArithmeticDomainSyntax.rename_formula_comp;repeat rewrite ArithmeticEquality.rename_term_comp in V.
 exact (go _ _ y (ArithmeticSourceStageSelection.compose _ _ _ _ _ m mh) V).
Qed.
End ArithmeticProjectedRawInput.
Print Assumptions ArithmeticProjectedRawInput.observe.
