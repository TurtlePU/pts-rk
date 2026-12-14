(** Expose both raw substitutions and the actual bounded standard path
    between them, identifying its first term with an independently chosen
    substitution and keeping the original ReadN count. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticClauseFormula
 ArithmeticDomainSyntax ArithmeticGuardedSubstitutionSweep ArithmeticLiftedPassAgreementEffects ArithmeticConstructedSubstitutionSyntax ArithmeticCountedModelBounds
 ArithmeticStandardChainSyntax ArithmeticStandardSubstitutionBudget ArithmeticStandardProgram ArithmeticFusedSymbolicReadSubstitution
 ArithmeticProjectedRawInput ArithmeticTypedSourcePackets ArithmeticHereditaryNormalSetup ArithmeticFusedZeroFrameProvider ArithmeticSourceModelWitnesses.
Module ArithmeticFusedSymbolicReadPath.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation mod W R:=(model W R (Succ W)).
Local Abbreviation raw:=ArithmeticGuardedSubstitutionSweep.raw. Local Abbreviation std:=ArithmeticStandardProgram.fact.
Local Abbreviation chain:=ArithmeticStandardChainSyntax.chain. Local Abbreviation count:=ArithmeticConstructedSubstitutionSyntax.counted.
Local Abbreviation package:=ArithmeticConstructedSubstitutionSyntax.package. Local Abbreviation pt:=ArithmeticConstructedSubstitutionSyntax.point.
Local Abbreviation common:=ArithmeticCountedModelBounds.common. Local Abbreviation nf:=ArithmeticCountedModelBounds.normal.
Local Abbreviation hp:=ArithmeticCountedModelBounds.path. Local Abbreviation sd:=ArithmeticCountedModelBounds.standard.
Local Abbreviation sub:=ArithmeticCountedModelBounds.sub. Local Abbreviation storage:=ArithmeticConstructedSubstitutionSyntax.storage.
Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped. Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let q:=constr:(and_right _ _ _ H) in field q].
Record path G n U t dest d old new:=Path {
  source_bound:term; source_table:term; source_model:derives G (mod source_bound source_table);
  source:derives G (raw source_bound source_table t U old); target:derives G (raw source_bound source_table dest U new);
  region:term; defaults:term; heads:term; runs:term; syntax:term; normal:term; links:term; table:term;
  models:derives G (chain region defaults heads runs syntax normal links table);
  steps:term; cost:derives G (Le steps d); reduction:derives G (std runs table n old steps new) }.
Definition output G n U t dest d old Z:=forall J f new,ext G J f->
 path J (rn f n)(rn f U)(rn f t)(rn f dest)(rn f d)(rn f old) new->derives J (rename_formula f Z).
Definition carry G n U t dest d old Z J f (m:ext G J f)(use:output G n U t dest d old Z):
 output J (rn f n)(rn f U)(rn f t)(rn f dest)(rn f d)(rn f old)(rename_formula f Z).
Proof.
 intros K h new mh p;rewrite ArithmeticDomainSyntax.rename_formula_comp;repeat rewrite rename_term_comp in p.
 exact (use K _ new (ArithmeticFusedZeroFrameProvider.compose _ _ _ _ _ m mh) p).
Defined.
Definition open_count G C S n a b i mass Z (H:derives G (count C S n a b i mass Zero))
 (go:forall J f k,ext G J f->derives J (Le k (rn f i))->derives J (std (rn f (sd C))(rn f S)(rn f n)(rn f a)k(rn f b))->derives J (rename_formula f Z)):derives G Z.
Proof.
 eapply ex_elim;[exact H|];match goal with |-derives (?F::?L) _=>pose (m:=ArithmeticSourceModelWitnesses.under_binder G F);pose (obs:=here L F) end.
 eapply (go _ Datatypes.S (Var 0) m);[|eapply and_right;exact obs].
 eapply right_equality;[|eapply and_left;exact obs];eapply transitivity;[apply addition_right,arithmetic,multiplication_zero|apply arithmetic,addition_zero].
Defined.
Definition from_point G C n U t dest d old i D T R N H S a b mass W Q Z (bound:derives G (Le i d))
 (pt0:derives G (pt C n Zero U U Zero t i dest D T R N H S a b mass))(mq:derives G (mod W Q))(old0:derives G (raw W Q t U old))
 (go:output G n U t dest d old Z):derives G Z.
Proof.
 assert (D0:derives G (mod (sub C)D)) by (field pt0).
 assert (base:derives G (chain (common C)(nf C)(hp C)(sd C) R N H S)) by
  (unfold chain;apply and_intro;[field pt0|apply and_intro;[field pt0|apply and_intro;field pt0]]).
 assert (rawa:derives G (raw (sub C)D t U a)) by (field pt0).
 assert (rawb:derives G (raw (sub C)D dest U b)) by (field pt0).
 pose (same:=ArithmeticLiftedPassAgreementEffects.raw G (sub C)D W Q U t a old D0 mq rawa old0).
 eapply (open_count G C S n a b i mass Z);[field pt0|];intros J f k m cost run.
 pose proof (m _ D0) as mr;rewrite model_rename in mr. pose proof (m _ base) as B;rewrite ArithmeticStandardChainSyntax.chain_rename in B.
 pose proof (m _ rawa) as aa;rewrite ArithmeticGuardedSubstitutionSweep.raw_ren in aa.
 pose proof (m _ rawb) as bb;rewrite ArithmeticGuardedSubstitutionSweep.raw_ren in bb.
 apply (go J f (rn f b) m);refine (Path _ _ _ _ _ _ _ _ (rn f(sub C))(rn f D)mr _ bb _ _ _ _ _ _ _ _ B k (transitive _ _ _ _ cost (m _ bound)) _).
 - eapply (ArithmeticFactTransport.transport _ _ _ Substitute [Zero;rn f U;rn f t;rn f a]);[repeat split;first [apply eq_reflexivity|exact (m _ same)]|exact aa].
 - eapply (ArithmeticFactTransport.transport _ _ _ Context [rn f n;rn f a;k;rn f b]);[repeat split;first [apply eq_reflexivity|exact (m _ same)]|exact run].
Defined.
Definition at_package G C n U t dest d old i W R Z (bound:derives G (Le i d))(pack:derives G (package C n Zero U U Zero t i dest))
 (mr:derives G (mod W R))(orig:derives G (raw W R t U old))(go:output G n U t dest d old Z):derives G Z.
Proof.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact pack];unfold ArithmeticQuantifierBlocks.raise.
 match goal with |-derives (?F::?L) _=>pose (m:=ArithmeticSourceModelWitnesses.under_block 9 G (storage C) F);pose (point:=here L F) end.
 pose proof (m _ mr) as mm;rewrite model_rename in mm;pose proof (m _ orig) as r;rewrite ArithmeticGuardedSubstitutionSweep.raw_ren in r.
 eapply (from_point _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (m _ bound) point mm r).
 exact (carry _ _ _ _ _ _ _ _ _ _ m go).
Defined.
Theorem named G P n U t dest d W R old Z (M:derives G (conditions P))(read:derives G (ArithmeticTypedSourcePackets.read P (Succ n)t d dest))
 (su:sc G n U)(mr:derives G (mod W R))(orig:derives G (raw W R t U old))(go:output G n U t dest d old Z):derives G Z.
Proof.
 eapply (ArithmeticFusedSymbolicReadSubstitution.from_read G P n U t d dest Z M read su);intros J f C i m cost pack.
 pose proof (m _ mr) as mm;rewrite model_rename in mm;pose proof (m _ orig) as r;rewrite ArithmeticGuardedSubstitutionSweep.raw_ren in r.
 exact (at_package J C _ _ _ _ _ _ i _ _ _ cost pack mm r (carry _ _ _ _ _ _ _ _ _ _ m go)).
Qed.
End ArithmeticFusedSymbolicReadPath.
Print Assumptions ArithmeticFusedSymbolicReadPath.named.
