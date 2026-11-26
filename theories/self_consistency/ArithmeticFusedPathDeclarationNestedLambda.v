(** A lambda at any depth of the typed source chart retains the actual
    codomain grade at its physical body mark. The component observations
    may come from an independent formation of its product classifier. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticRankedLookupInterfaces ArithmeticBinaryConstructors ArithmeticCallCongruence
 ArithmeticRankStampWitness ArithmeticRankedRedexProgram ArithmeticFactTransport ArithmeticTreeDeductions ArithmeticSelectedStampWitness ArithmeticSelectedLambdaComparison
 ArithmeticFusedSelectedTypedMark ArithmeticFusedSelectedTypedMarkTable ArithmeticFusedSelectedTypedMarkView ArithmeticFusedOccurrenceCopyInterface
 ArithmeticFusedOccurrenceCopySweepCode ArithmeticSelectedStampLeaves ArithmeticWorkerBodyLabelledLambda ArithmeticUniformLambdaView ArithmeticFusedOccurrenceCopyInterfaceUse.
Module ArithmeticFusedPathDeclarationNestedLambda.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation rn:=rename_term. Local Abbreviation lam:=(binary TLam). Local Abbreviation pi:=(binary TPi). Local Abbreviation xt:=(binary GExtend).
Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades. Local Abbreviation src:=ArithmeticSelectedLambdaComparison.source.
Local Abbreviation read0:=ArithmeticFusedOccurrenceCopyInterface.reading. Local Abbreviation graph:=ArithmeticFusedSelectedTypedMarkTable.model.
Local Abbreviation row:=ArithmeticFusedSelectedTypedMark.row. Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp.
Lemma read_ren X n t l i j f:rename_formula f(read0(src X)n t l i j)=read0(src(ren f X))(rn f n)(rn f t)(rn f l)(rn f i)(rn f j).
Proof. rewrite ArithmeticFusedOccurrenceCopyInterface.reading_ren;apply ArithmeticFusedOccurrenceCopyInterface.reading_ext;intros [|[|[|k]]];reflexivity. Qed.
Definition sorted_at G P n D m E A a i (N:derives G(Eq n m))(C:derives G(Eq D E))
 (old:derives G(ArithmeticWorkerBodyLabelledLambda.sorted P n D A a i)):derives G(ArithmeticWorkerBodyLabelledLambda.sorted P m E A a i).
Proof. apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ old)];repeat first[split|apply eq_reflexivity|exact tt|assumption]|exact(and_right _ _ _ old)]. Qed.
Theorem reading G X Z n D A t U V a i b j l (mx:derives G(conditions(obs X)))(chart:derives G(graph X Z))
 (node:derives G(row X Z n D(lam A t)(pi U V)l))(price:derives G(grades(obs X)n D U V a i b j)):
 derives G(read0(src X)n(lam A t)l i j).
Proof.
 eapply ArithmeticFusedSelectedTypedMarkView.invert_bounded;[exact chart|exact node|];intros K f r s more rooms en ed et eT el hdr kids.
 rewrite ArithmeticBinaryConstructors.binary_rename in et,eT.
 destruct r as [[]|[]|];try solve[apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact et];discriminate].
 rewrite read_ren,ArithmeticBinaryConstructors.binary_rename.
 pose(Y:=ren f X). pose(P:=obs Y). pose(base:=and_left _ _ _ hdr). pose(auth:=and_right _ _ _ hdr).
 pose(left:=and_left _ _ _ (and_right _ _ _ base)). pose(right:=and_left _ _ _ (and_right _ _ _ auth)).
 pose(now:=and_right _ _ _ (and_right _ _ _ auth)).
 pose proof(more _ price)as expected;rewrite ArithmeticRankedLookupInterfaces.grades_ren in expected.
 pose proof(more _ mx)as m;rewrite conditions_rename in m.
 assert(local:derives K(grades P(rn f n)(rn f D)(s 0)(s 4)(s 3)(s 5)(s 9)(s 10))).
 { apply and_intro;eapply sorted_at;[apply symmetry;exact en|apply symmetry;exact ed|exact left|apply successor,symmetry;exact en|
    apply ArithmeticBinaryConstructors.binary_equal;[apply symmetry;exact ed|apply eq_reflexivity]|exact right]. }
 pose(agree:=ArithmeticRankedLookupInterfaces.compare K P(rn f n)(rn f D)(s 0)(s 4)(rn f U)(rn f V)(s 3)(s 5)(s 9)(s 10)(rn f a)(rn f i)(rn f b)(rn f j)m local expected
 (symmetry _ _ _ (transitivity _ _ _ _ eT(and_left _ _ _ auth)))).
 pose(w:=fun k=>nth k[s 0;s 1;s 6;s 7;s 8;Zero;s 11]Zero).
 eapply(ArithmeticFusedOccurrenceCopyInterface.pack K(src Y)(rn f n)(lam(rn f A)(rn f t))(rn f l)(rn f i)(rn f j)w 0).
 - intros k lim;rewrite Nat.add_0_r;do 7(destruct k as [|k];[first[apply rooms;lia|apply zero]|]);lia.
 - apply and_intro;[exact et|apply and_intro].
   + eapply transitivity;[exact el|apply ArithmeticCallCongruence.pair_equal;[apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|exact(and_left _ _ _ agree)]|apply eq_reflexivity]].
   + eapply ArithmeticFactTransport.transport;[|exact now];repeat first[split|exact tt|apply eq_reflexivity|apply successor,symmetry;exact en|exact(and_right _ _ _ agree)].
Qed.
End ArithmeticFusedPathDeclarationNestedLambda.
Print Assumptions ArithmeticFusedPathDeclarationNestedLambda.reading.
