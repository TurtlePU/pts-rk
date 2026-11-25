(** A lifted beta row at a zero-capped node would already have had a
    lambda in its source function. The applications admitted at zero
    force that function's head flag to be zero. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTreeCodes ArithmeticCallSyntax
 ArithmeticCallCongruence ArithmeticPairDeductions ArithmeticTreeDeductions ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticRankedRedexProgram
 ArithmeticRankedRedexCases ArithmeticRankedOccurrenceInduction ArithmeticUniformSweepNormal ArithmeticLiftedPassProgram ArithmeticLiftedPassCases
 ArithmeticLiftedPassConstructors ArithmeticFusedSymbolicZeroSweepSyntax.
Module ArithmeticFusedSymbolicZeroSweepNodes.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticFusedSymbolicZeroSweepSyntax.ArithmeticFusedSymbolicZeroSweepSyntax.
Local Abbreviation fs:=(nat->term). Local Abbreviation pair:=ArithmeticTreeCodes.pair_term.
Local Abbreviation bind:=ArithmeticRankedRedexProgram.Binder. Local Abbreviation app:=ArithmeticRankedRedexProgram.Application.
Local Abbreviation leaf:=ArithmeticRankedRedexProgram.Leaf. Local Abbreviation Ksrc:=ArithmeticRankedRedexCases.source.
Local Abbreviation Klabel:=ArithmeticRankedRedexCases.stamp. Local Abbreviation Psrc:=ArithmeticLiftedPassProgram.source.
Local Abbreviation Pold:=ArithmeticLiftedPassProgram.old. Local Abbreviation Pout:=ArithmeticLiftedPassProgram.dest.
Local Abbreviation Pnew:=ArithmeticLiftedPassProgram.label. Local Abbreviation Pobs:=ArithmeticLiftedPassCases.observations.
Local Abbreviation lhs:=ArithmeticLiftedPassProgram.function. Local Abbreviation lmark:=ArithmeticLiftedPassProgram.function_label.
Local Abbreviation mapped:=ArithmeticRankedOccurrenceInduction.mapped. Local Abbreviation packed:=ArithmeticRankedRedexCases.data.
Definition moved_child G p d x l n t z u a (IH:derives G (row p d x l))(zero:derives G (Eq d Zero))
 (raw:derives G (Eq t x))(tag:derives G (Eq z l))(obs:derives G (step p n t z u a)):derives G (same t z u a).
Proof.
 assert (E:derives G (step p n x l u a)) by (eapply ArithmeticFactTransport.transport;[|exact obs];repeat first [split|exact tt|apply eq_reflexivity|assumption]).
 pose proof (use G p d x l n u a IH zero E) as R;apply and_intro;[eapply transitivity;[eapply and_left;exact R|apply symmetry;exact raw]|eapply transitivity;[eapply and_right;exact R|apply symmetry;exact tag]].
Defined.
Definition children G p (s r:fs) tag hd hs n m fn fl arg al
 (I:derives G (row p (s 0)(s 2)(s 4)))(J:derives G (row p (s 0)(s 3)(s 5)))(zero:derives G (Eq (s 0) Zero))
 (raw:derives G (Eq (binary tag (r 1)(r 2))(binary tag (s 2)(s 3))))
 (deco:derives G (Eq (pair hd (pair (r 3)(r 4)))(pair hs (pair (s 4)(s 5)))))
 (L:derives G (step p n (r 1)(r 3) fn fl))(R:derives G (step p m (r 2)(r 4) arg al)):
 derives G (And (same (r 1)(r 3) fn fl)(same (r 2)(r 4) arg al)).
Proof.
 pose (eq:=ArithmeticPairDeductions.second _ _ _ _ _ deco);apply and_intro.
 - eapply moved_child;[exact I|exact zero|eapply ArithmeticBinaryConstructors.binary_first;exact raw|eapply ArithmeticPairDeductions.first;exact eq|exact L].
 - eapply moved_child;[exact J|exact zero|eapply ArithmeticBinaryConstructors.binary_second;exact raw|eapply ArithmeticPairDeductions.second;exact eq|exact R].
Defined.
Definition effect G tag hd x y l r a b c d
 (children0:derives G (And (same x l a c)(same y r b d))):
 derives G (same (binary tag x y)(pair hd (pair l r))(binary tag a b)(pair hd (pair c d))).
Proof.
 pose (L:=and_left _ _ _ children0);pose (R:=and_right _ _ _ children0).
 apply and_intro;[apply ArithmeticBinaryConstructors.binary_equal|apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|apply ArithmeticCallCongruence.pair_equal]];
 first [eapply and_left;exact L|eapply and_left;exact R|eapply and_right;exact L|eapply and_right;exact R].
Defined.
Definition impossible G p s r (M:derives G (ArithmeticRankedRedexCases.model_at p))
 (src:ArithmeticRankedRedexCases.left G (app false) p s)
 (shape:derives G (Eq (s 2)(binary TLam (r 7)(r 11)))):derives G Bot.
Proof.
 assert (L:derives G (ArithmeticRankedRedexCases.entry p (s 0)(s 1)(binary TLam (r 7)(r 11))(s 4)(s 6) Zero)) by
  (eapply ArithmeticFactTransport.transport;[|exact src];repeat first [split|exact tt|apply eq_reflexivity|exact shape]).
 eapply imp_elim;[apply arithmetic,successor_nonzero|apply symmetry;exact (ArithmeticUniformSweepNormal.lambda_flag _ _ _ _ _ _ _ _ _ M L)].
Defined.
Local Ltac two_leaves:=apply and_intro;apply eq_reflexivity.
Local Ltac different E:=solve [apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact E];discriminate].
Definition fixed G p k s e r (M:derives G (ArithmeticRankedRedexCases.model_at p))
 (C:derives G (ArithmeticRankedRedexCases.constraints k s))(D:packed G k p s)(I:mapped G motive k p s)
 (Z:derives G (Eq (s 0) Zero))(T:derives G (Eq (Psrc e r)(Ksrc k s)))(A:derives G (Eq (Pold e r)(Klabel k s)))
 (V:derives G (Pobs (grid p) e r)):derives G (same (Psrc e r)(Pold e r)(Pout e r)(Pnew e r)).
Proof.
 destruct k as [[]|[]|[]],e as [[]|[]|v|];try two_leaves;try different T.
 all: try solve [apply false_elim;eapply imp_elim;[apply ArithmeticDiscreteOrder.successor_impossible|eapply transitive;[|apply ArithmeticOrderDeductions.zero];
 eapply right_equality;[exact Z|eapply transitive;[eapply and_left;exact C|eapply and_left;do 2 eapply and_right;exact C]]]].
 all: destruct I as [il ir].
 all: pose proof (and_left _ _ _ V) as rl;pose proof (and_right _ _ _ V) as rr.
 all: try solve [eapply effect;eapply (children G p s r);[exact il|exact ir|exact Z|exact T|exact A|exact rl|exact rr]].
 pose proof (children G p s r TApp (r 5)(s 10)(r 0)(r 0)(binary TLam (r 7)(r 11))(lmark ArithmeticLiftedPassProgram.Beta r)(r 8)(r 10) il ir Z T A rl (and_left _ _ _ rr)) as F.
 apply false_elim;eapply (impossible G p s r);[exact M|exact (fst D)|apply symmetry;eapply transitivity;[do 2 eapply and_left;exact F|eapply ArithmeticBinaryConstructors.binary_first;exact T]].
Qed.
End ArithmeticFusedSymbolicZeroSweepNodes.
Print Assumptions ArithmeticFusedSymbolicZeroSweepNodes.fixed.
