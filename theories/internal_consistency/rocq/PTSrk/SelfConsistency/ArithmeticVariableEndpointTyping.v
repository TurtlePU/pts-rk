(** Select a numeral for an in-range outer variable directly in the
    destination table and type its normal representative there. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticTypedSourceLeafPackets ArithmeticNormalizedProgram ArithmeticFusedZeroSelection ArithmeticNormalCallBounds ArithmeticTermTowerBounds ArithmeticCallSyntax
 ArithmeticFusedZeroBinderPrice ArithmeticArgumentPruning ArithmeticNaturalTotality ArithmeticNumericEnvelopes ArithmeticTypedVariable ArithmeticTypingLocalConstructors
 ArithmeticScopeConstructors ArithmeticNormalConstructors ArithmeticSourceModelWitnesses ArithmeticFormulaActions ArithmeticNormalizedFacts.
Module ArithmeticVariableEndpointTyping.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Local Abbreviation var:=(unary TVar).
Local Abbreviation norm:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation ty:=ArithmeticNormalizedProgram.Typing.
Local Abbreviation wf:=ArithmeticTypedSourceLeafPackets.wf.
Local Abbreviation raw P op xs:=(fact (syntax_table P)(Succ(syntax_bound P)) op xs).
Local Abbreviation aux:=ArithmeticNormalizedProgram.query.
Local Abbreviation head:=ArithmeticNormalCallBounds.both_head.
Local Abbreviation sum:=ArithmeticFusedZeroSelection.sum.
Local Abbreviation price:=ArithmeticNumericEnvelopes.head_limit.
Local Abbreviation env:=ArithmeticNumericEnvelopes.ambient.
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Opaque iterate.
Definition cost n D a U:=sum [invoke Scope [n;var a];aux ty [n;D;var a;U];head n (var a)].
Lemma cost_sub n D a U f:subst_term f (cost n D a U)=cost (subst_term f n)(subst_term f D)(subst_term f a)(subst_term f U).
Proof. unfold cost,sum,aux;cbn [fold_right subst_term];rewrite !ArithmeticCallSyntax.invoke_subst,ArithmeticNormalCallBounds.both_subst;reflexivity. Qed.
Lemma height_cost:height (cost (Var 0)(Var 1)(Var 2)(Var 3))<=256. Proof. vm_compute;lia. Qed.
Definition room G n D a U W (N:derives G (Le n W)) (C:derives G (Le D W)) (A:derives G (Le a W)) (B:derives G (Le U W)):
 derives G (Le (cost n D a U) (iterate 256 W)).
Proof.
 assert (all:forall i,derives G (Le (nth i [n;D;a;U] Zero) W)) by (intros [|[|[|[|i]]]];cbn [nth];try assumption;destruct i;apply zero).
 pose proof (expression_bound (cost (Var 0)(Var 1)(Var 2)(Var 3)) G _ W all) as H;rewrite cost_sub in H.
 eapply transitive;[exact H|apply height_monotone;exact height_cost].
Qed.
Definition at_code G P n D a i U W (M:derives G (conditions P)) (H:derives G (wf P n D)) (N:derives G (raw P Natural [a;i]))
 (L:derives G (lookup P D i U)) (I:derives G (Le (Succ i) n)) (K:derives G (Le (cost n D a U) W))
 (BS:derives G (Le W (syntax_bound P))) (BN:derives G (Le W (normal_bound P))):derives G (And (typing P n D (var a) U) (norm P n (var a))).
Proof.
 assert (sp:derives G (Le (invoke Scope [n;var a]) (syntax_bound P))) by (eapply transitive;[|eapply transitive;[exact K|exact BS]];unfold cost;ArithmeticFusedZeroSelection.pick).
 assert (nn:derives G (Le (head n (var a)) (normal_bound P))) by (eapply transitive;[|eapply transitive;[exact K|exact BN]];unfold cost;ArithmeticFusedZeroSelection.pick).
 pose proof (ArithmeticScopeConstructors.leaf G true _ _ n a i (original_model _ _ M) N I sp) as SC.
 apply and_intro.
 - eapply ArithmeticTypingLocalConstructors.variable;[exact (normal_model _ _ M)|exact H|exact N|exact L|exact I|].
   eapply transitive;[|eapply transitive;[exact K|exact BN]];unfold cost;ArithmeticFusedZeroSelection.pick.
 - eapply ArithmeticNormalConstructors.atomic;[exact (normal_model _ _ M)| |eapply transitive;[exact (ArithmeticNormalCallBounds.kind_bound _ true n (var a))|exact nn]].
   eapply (ArithmeticNormalConstructors.leaf _ true);[exact (normal_model _ _ M)|exact SC|eapply transitive;[exact (ArithmeticNormalCallBounds.kind_bound _ false n (var a))|exact nn]].
Qed.
Definition numeral n:=Exp (env n).
Lemma numeral_sub n f:subst_term f (numeral n)=numeral (subst_term f n).
Proof. unfold numeral;cbn [subst_term];rewrite ArithmeticNaturalTotality.ambient_subst;reflexivity. Qed.
Lemma price_height:height (price (Var 0))<=128. Proof. vm_compute;lia. Qed.
Lemma numeral_height:height (numeral (Var 0))<=128. Proof. vm_compute;lia. Qed.
Definition select G P i W F (M:derives G (conditions P)) (I:derives G (Le i W)) (BS:derives G (Le (iterate 128 W)(syntax_bound P)))
 (use:forall J f b,ext G J f->derives J (raw (rename_parameters f P) Natural [b;rn f i])->derives J (Le b (iterate 128 (rn f W)))->derives J (rename_formula f F)):derives G F.
Proof.
 pose proof (ArithmeticFusedZeroBinderPrice.one price _ ArithmeticNumericEnvelopes.head_limit_subst eq_refl G i W I) as pc.
 pose proof (ArithmeticFusedZeroBinderPrice.one numeral _ numeral_sub eq_refl G i W I) as nc.
 assert (p:derives G (Le (price i)(syntax_bound P))) by (eapply transitive;[exact pc|eapply transitive;[apply height_monotone;exact price_height|exact BS]]).
 assert (b:derives G (Le (numeral i)(iterate 128 W))) by (eapply transitive;[exact nc|apply height_monotone;exact numeral_height]).
 eapply ex_elim;[exact (ArithmeticNaturalTotality.natural_total _ _ _ i (original_model _ _ M) p)|].
 match goal with |-derives (?A::?K) _=>pose (m:=ArithmeticSourceModelWitnesses.under_binder G A);pose proof (here K A) as h end.
 apply (use _ S (Var 0) m);[do 2 eapply and_right;exact h|].
 eapply transitive;[eapply and_left;exact h|];pose proof (m _ b) as g;cbn [rename_formula] in g;rewrite iterate_rename in g;exact g.
Qed.
End ArithmeticVariableEndpointTyping.
Print Assumptions ArithmeticVariableEndpointTyping.select.
Print Assumptions ArithmeticVariableEndpointTyping.at_code.
