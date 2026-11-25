(** A single head-path observer for every digit of a physical greedy
    history. Recover a path at the price of its input and its count, even
    when its original scope is known in an entirely separate observer. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticHeadPathProgram ArithmeticCountedModelCarrier
 ArithmeticHeadRecoveryCapacity ArithmeticTermTowerBounds ArithmeticScopeModelRecovery ArithmeticScopeCarrier ArithmeticModelCarrier ArithmeticRelativeModelCarrier
 ArithmeticProjectedRawInput ArithmeticFusedZeroSelection ArithmeticSourceModelWitnesses ArithmeticStandardChainSyntax ArithmeticFusedSymbolicReadSubstitution
 ArithmeticSuccessorDeductions.
Module ArithmeticFusedSymbolicRoundHeadStore.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term. Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation sum:=ArithmeticFusedZeroSelection.sum. Local Abbreviation hp:=ArithmeticHeadPathProgram.fact. Local Abbreviation small:=ArithmeticHeadRecoveryCapacity.limit.
Local Abbreviation mod W R:=(model W R (Succ W)). Local Abbreviation norm W R N T:=(ArithmeticNormalizedFacts.model N R (Succ W) T (Succ N)).
Local Abbreviation head N T P H:=(ArithmeticHeadPathProgram.model P T (Succ N) H).
Definition models C R N H:=And (mod C R)(And (norm C R C N)(head C N C H)).
Lemma models_ren C R N H f:rename_formula f (models C R N H)=models (rn f C)(rn f R)(rn f N)(rn f H).
Proof. unfold models;cbn [rename_formula];rewrite model_rename,ArithmeticNormalizedFacts.model_rename,ArithmeticHeadPathProgram.model_rename;reflexivity. Qed.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let a:=constr:(and_right _ _ _ h) in field a].
Definition fresh G C Z (go:forall J f R N H,ext G J f->derives J (models (rn f C)R N H)->derives J (rename_formula f Z)):derives G Z.
Proof.
 eapply (ArithmeticFusedSymbolicReadSubstitution.fresh G C);intros J f R N H S m cm;apply (go J f R N H m).
 unfold models;apply and_intro;[exact (ArithmeticStandardChainSyntax.original _ _ _ _ _ _ _ _ _ cm)|apply and_intro;
 [exact (ArithmeticStandardChainSyntax.normal _ _ _ _ _ _ _ _ _ cm)|exact (ArithmeticStandardChainSyntax.head _ _ _ _ _ _ _ _ _ cm)]].
Defined.
Definition height:=ArithmeticHeadRecoveryCapacity.fixed_height.
Definition capacity A:=ArithmeticTermTowerBounds.iterate height A.
Local Ltac member xs:=unfold xs;repeat first [apply ArithmeticFusedZeroSelection.first|apply ArithmeticFusedZeroSelection.further].
Theorem recover G W R N T P H C S Q K A n t j u (mr:derives G (mod W R))(mn:derives G (norm W R N T))(mh:derives G (head N T P H))
 (mt:derives G (models C S Q K))(cost:derives G (Le (capacity A) C))(dn:derives G (Le n A))(dt:derives G (Le t A))(dj:derives G (Le j A))
 (scope:sc G n t)(h:derives G (hp P H n t j u)):derives G (hp C K n t j u).
Proof.
 destruct scope as [B [F [mf st]]];pose (fields:=[W;N;P;B]);pose (E:=sum fields).
 eapply (fresh G E);intros J g U V D m md.
 pose proof (m _ mr) as r0;rewrite model_rename in r0;pose proof (m _ mn) as n0;rewrite ArithmeticNormalizedFacts.model_rename in n0;
 pose proof (m _ mh) as h0;rewrite ArithmeticHeadPathProgram.model_rename in h0.
 pose proof (m _ mt) as m0;rewrite models_ren in m0;pose proof (m _ h) as root;rewrite ArithmeticHeadPathProgram.fact_rename in root.
 pose proof (m _ st) as sc0;rewrite fact_rename in sc0;pose proof (m _ mf) as f0;rewrite model_rename in f0.
 assert (pay:forall x,ArithmeticFusedZeroSelection.position x fields->derives J (Le (rn g x)(rn g E))) by
 (intros x inside;exact (m _ (ArithmeticFusedZeroSelection.component G fields x inside))).
 assert (w0:derives J (Le (rn g W)(rn g E))) by (apply pay;member fields).
 assert (w1:derives J (Le (rn g N)(rn g E))) by (apply pay;member fields).
 pose (included:=ArithmeticRelativeModelCarrier.included_models J ArithmeticNormalizedProgram.program (rn g N)(rn g E)(rn g R)(Succ(rn g W))U(Succ(rn g E))(rn g T)V w1
 (ArithmeticSuccessorDeductions.successor_monotone _ _ _ w0)(ArithmeticModelCarrier.original_included _ _ _ _ _ w0 r0 (and_left _ _ _ md))n0 (and_left _ _ _ (and_right _ _ _ md))).
 rewrite ArithmeticHeadPathProgram.fact_rename;eapply (ArithmeticHeadRecoveryCapacity.recover J (rn g E)U(rn g E)V(rn g E)D (rn g C)(rn g S)(rn g Q)(rn g K));
 [field md|field md|field md|field m0|field m0|field m0| | |].
 - pose proof (m _ cost) as cc;cbn [rename_formula] in cc;unfold capacity in cc;rewrite ArithmeticTermTowerBounds.iterate_rename in cc.
   eapply transitive;[eapply ArithmeticHeadRecoveryCapacity.tower_bound;[exact (m _ dn)|exact (m _ dt)|exact (m _ dj)]|exact cc].
 - eapply (ArithmeticModelCarrier.original_fact J (rn g B)(rn g E));[apply pay;member fields|exact f0|field md|exact sc0].
 - eapply (ArithmeticCountedModelCarrier.head J (rn g P)(rn g H)(rn g N)(rn g T)(rn g E)D(rn g E)V);[apply pay;member fields|exact w1|exact included|exact h0|field md|exact root].
Qed.
End ArithmeticFusedSymbolicRoundHeadStore.
Print Assumptions ArithmeticFusedSymbolicRoundHeadStore.recover.
