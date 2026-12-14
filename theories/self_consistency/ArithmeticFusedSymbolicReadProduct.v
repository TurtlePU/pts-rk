(** A ReadN to a product gives a path from the independently named
    substituted source to a literal product. Its domain uses the original
    replacement, and its codomain uses the actual lifted replacement. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticClauseFormula
 ArithmeticSubstitutionNodeView ArithmeticGuardedSubstitutionSweep ArithmeticFusedSymbolicReadPath ArithmeticStandardChainSyntax ArithmeticStandardProgram ArithmeticProjectedRawInput
 ArithmeticHereditaryNormalSetup ArithmeticTypedSourcePackets ArithmeticDomainSyntax ArithmeticFusedZeroFrameProvider ArithmeticSourceModelWitnesses.
Module ArithmeticFusedSymbolicReadProduct.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Local Abbreviation rn:=rename_term. Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation path:=ArithmeticFusedSymbolicReadPath.path. Local Abbreviation pi:=(binary TPi). Local Abbreviation raw:=ArithmeticGuardedSubstitutionSweep.raw.
Local Abbreviation mod W R:=(model W R (Succ W)). Local Abbreviation chain:=ArithmeticStandardChainSyntax.chain. Local Abbreviation std:=ArithmeticStandardProgram.fact.
Definition moved G n U t A B d old new J f (m:ext G J f)(p:path G n U t (pi A B) d old new):path J
 (rn f n)(rn f U)(rn f t)(pi (rn f A)(rn f B))(rn f d)(rn f old)(rn f new).
Proof.
 destruct p as [W R mr src result A0 B0 C V T N H S models k cost run].
 refine (ArithmeticFusedSymbolicReadPath.Path _ _ _ _ _ _ _ _ (rn f W)(rn f R) _ _ _ (rn f A0)(rn f B0)(rn f C)(rn f V)
 (rn f T)(rn f N)(rn f H)(rn f S) _ (rn f k)(m _ cost) _).
 - pose proof (m _ mr) as z;rewrite model_rename in z;exact z.
 - pose proof (m _ src) as z;rewrite ArithmeticGuardedSubstitutionSweep.raw_ren in z;exact z.
 - pose proof (m _ result) as z;rewrite ArithmeticGuardedSubstitutionSweep.raw_ren,binary_rename in z;exact z.
 - pose proof (m _ models) as z;rewrite ArithmeticStandardChainSyntax.chain_rename in z;exact z.
 - pose proof (m _ run) as z;rewrite ArithmeticStandardProgram.fact_rename in z;exact z.
Defined.
Record product G n U t A B d old terminal dom cod lift:=Product {
  reduction:path G n U t (pi A B)d old terminal;
  shape:derives G (Eq terminal (pi dom cod));
  shifted:derives G (fact (ArithmeticFusedSymbolicReadPath.source_table _ _ _ _ _ _ _ _ reduction)
   (Succ(ArithmeticFusedSymbolicReadPath.source_bound _ _ _ _ _ _ _ _ reduction)) Shift [Zero;U;lift]);
  first:derives G (raw (ArithmeticFusedSymbolicReadPath.source_bound _ _ _ _ _ _ _ _ reduction)
   (ArithmeticFusedSymbolicReadPath.source_table _ _ _ _ _ _ _ _ reduction) A U dom);
  second:derives G (fact (ArithmeticFusedSymbolicReadPath.source_table _ _ _ _ _ _ _ _ reduction)
   (Succ(ArithmeticFusedSymbolicReadPath.source_bound _ _ _ _ _ _ _ _ reduction)) Substitute [Succ Zero;lift;B;cod]) }.
Definition output G n U t A B d old Z:=forall J f terminal dom cod lift,ext G J f->
 product J (rn f n)(rn f U)(rn f t)(rn f A)(rn f B)(rn f d)(rn f old) terminal dom cod lift->derives J (rename_formula f Z).
Definition carry G n U t A B d old Z J f (m:ext G J f)(go:output G n U t A B d old Z):
 output J (rn f n)(rn f U)(rn f t)(rn f A)(rn f B)(rn f d)(rn f old)(rename_formula f Z).
Proof.
 intros K h c v w l mh value;rewrite ArithmeticDomainSyntax.rename_formula_comp;repeat rewrite rename_term_comp in value.
 exact (go K _ c v w l (ArithmeticFusedZeroFrameProvider.compose _ _ _ _ _ m mh) value).
Defined.
Definition at_target G n U t A B d old terminal Z (p:path G n U t (pi A B) d old terminal)(go:output G n U t A B d old Z):derives G Z.
Proof.
 pose (W:=ArithmeticFusedSymbolicReadPath.source_bound _ _ _ _ _ _ _ _ p);pose (R:=ArithmeticFusedSymbolicReadPath.source_table _ _ _ _ _ _ _ _ p).
 pose (children:=ArithmeticSubstitutionNodeView.node_view G PiNode W R Zero U A B terminal
 (ArithmeticFusedSymbolicReadPath.source_model _ _ _ _ _ _ _ _ p)(ArithmeticFusedSymbolicReadPath.target _ _ _ _ _ _ _ _ p)).
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact children];unfold ArithmeticQuantifierBlocks.raise.
 match goal with |-derives (?F::?L) _=>pose (m:=ArithmeticSourceModelWitnesses.under_block 3 G W F);pose (parts:=here L F) end.
 pose (g:=fun i=>3+i);pose (next:=moved _ _ _ _ _ _ _ _ _ _ _ m p).
 eapply (go _ g (rn g terminal)(Var 2)(Var 1)(Var 0) m).
 destruct p as [w r mr raw0 raw1 a b c v T N H S mt k price run].
 refine (Product _ _ _ _ _ _ _ _ _ _ _ _ next _ _ _ _);[eapply and_left;exact parts|eapply and_left;eapply and_right;exact parts|eapply and_left;do 2 eapply and_right;exact parts|do 3 eapply and_right;exact parts].
Defined.
Theorem named G P n U t A B d W R old Z (M:derives G (conditions P))(read:derives G (ArithmeticTypedSourcePackets.read P (Succ n)t d (pi A B)))
 (scope:sc G n U)(mr:derives G (mod W R))(orig:derives G (raw W R t U old))(go:output G n U t A B d old Z):derives G Z.
Proof.
 eapply (ArithmeticFusedSymbolicReadPath.named G P n U t (pi A B)d W R old Z M read scope mr orig);intros J f z m path0;rewrite binary_rename in path0.
 exact (at_target J _ _ _ _ _ _ _ z _ path0 (carry _ _ _ _ _ _ _ _ _ _ _ m go)).
Qed.
End ArithmeticFusedSymbolicReadProduct.
Print Assumptions ArithmeticFusedSymbolicReadProduct.named.
