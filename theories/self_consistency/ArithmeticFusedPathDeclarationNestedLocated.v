(** At a signed occurrence of the initial source the independent product
    formation determines both prices of the real copied lambda. *)
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticFactTransport ArithmeticTypedEnvironmentSyntax ArithmeticRankStampWitness ArithmeticBinaryConstructors ArithmeticCallSyntax ArithmeticTreeDeductions ArithmeticHereditaryNormalSetup ArithmeticFusedZeroHead
 ArithmeticRankedLookupInterfaces ArithmeticRankedRedexCases ArithmeticRankedRedexProgram ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves
 ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticFusedPathDeclarationNestedFunding ArithmeticFusedSelectedIndexedActivation ArithmeticFusedSelectedTypedMarkView
 ArithmeticFusedPathDeclarationNestedLambda ArithmeticFusedPathDeclarationNestedCopy ArithmeticFusedOccurrenceCopyShiftReconstruction ArithmeticUniformRankedNodes
 ArithmeticFusedSelectedPathStart ArithmeticOffsetSubstitutionSetup ArithmeticOccurrenceCopyDescent ArithmeticDevelopedReturnPrices ArithmeticUniformLambdaView ArithmeticFusedSelectedQuerySource ArithmeticFusedSelectedIndexedPath.
Module ArithmeticFusedPathDeclarationNestedLocated.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation state:=ArithmeticFusedPathDeclarationNestedFunding.basis. Local Abbreviation inp:=ArithmeticFusedSelectedIndexedActivation.contents.
Local Abbreviation rank:=ArithmeticRankedRedexCases.entry. Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars. Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades.
Local Abbreviation pi:=(binary TPi). Local Abbreviation lam:=(binary TLam). Local Abbreviation xt:=(binary GExtend). Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation rp:=ArithmeticOffsetSubstitutionSetup.rename_parameters.
Theorem prices G X Z P w p A B h0 N E b c n x D t l L v al bl gv dom U V a i z j g h d bg fh
 (S:state G X Z P w p A B h0)
 (src0:derives G(inp X Z P w N E b c n x(lam D t)l(lam L v)(bind gv dom al bl)(pi U V)g h))
 (expect:derives G(grades(obs X)N E U V a i z j))(target:derives G(rank(pars p)d(Succ n)v bl bg fh)):
 derives G(And(Eq i dom)(Eq j bg)).
Proof.
 eapply ArithmeticFusedSelectedTypedMarkView.invert;[exact(ArithmeticFusedPathDeclarationNestedFunding.signed _ _ _ _ _ _ _ _ _ S)|exact(and_left _ _ _ (and_right _ _ _ src0))|].
 intros K f r s mv en ed et eT el hdr kids;rewrite ArithmeticBinaryConstructors.binary_rename in et,eT.
 destruct r as [[]|[]|];try solve[apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact et];discriminate].
 pose(Y:=ren f X);pose(pp:=rr f p);pose(Pf:=rp f P);pose(ww:=rr f w).
 pose(st:=ArithmeticFusedPathDeclarationNestedFunding.lift _ _ _ _ _ _ _ _ _ K f mv S).
 pose(m:=ArithmeticFusedPathDeclarationNestedFunding.originals _ _ _ _ _ _ _ _ _ st).
 pose proof(mv _ src0)as initial;rewrite ArithmeticFusedSelectedIndexedActivation.contents_ren,!ArithmeticBinaryConstructors.binary_rename in initial;unfold bind in initial;rewrite !ArithmeticCallSyntax.pair_rename in initial.
 pose(line:=ArithmeticFusedSelectedIndexedActivation.source _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (eq_reflexivity _ _)et el(eq_reflexivity _ _)(eq_reflexivity _ _)initial).
 pose(loc:=and_left _ _ _ line);pose(ty:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ line))).
 pose(base:=and_left _ _ _ hdr);pose(cal:=and_right _ _ _ hdr).
 pose(de:=symmetry _ _ _ ed);pose(ne:=symmetry _ _ _ en);pose(ctx:=ArithmeticBinaryConstructors.binary_equal K GExtend _ _ _ _ de(eq_reflexivity K(s 0))).
 pose(ann:=ArithmeticFusedPathDeclarationNestedLambda.sorted_at _ _ _ _ _ _ _ _ _ ne de(and_left _ _ _ (and_right _ _ _ base))).
 pose(cod:=ArithmeticFusedPathDeclarationNestedLambda.sorted_at _ _ _ _ _ _ _ _ _ (successor _ _ _ ne) ctx(and_left _ _ _ (and_right _ _ _ cal))).
 assert(old:derives K(ArithmeticRankStampWitness.entry(obs Y)(ranks Y)(Succ(rn f N))(s 1)(s 8)(s 10)(s 11))).
 { eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ (and_right _ _ _ cal))];repeat first[split|apply eq_reflexivity|exact tt|apply successor;exact ne]. }
 pose proof(mv _ expect)as ex;rewrite ArithmeticRankedLookupInterfaces.grades_ren in ex.
 pose(comp:=ArithmeticRankedLookupInterfaces.compare K(obs Y)(rn f N)(rn f E)(rn f U)(rn f V)(s 0)(s 4)(rn f a)(rn f i)(rn f z)(rn f j)(s 3)(s 5)(s 9)(s 10)m ex(and_intro _ _ _ ann cod)(transitivity _ _ _ _ eT(and_left _ _ _ cal))).
 pose proof(mv _ target)as tar;rewrite ArithmeticFusedOccurrenceCopyShiftReconstruction.ent_ren in tar.
 pose(match0:=ArithmeticFusedPathDeclarationNestedCopy.at_fields K Y(rn f Z)Pf ww pp(rr f A)(rn f B)(rn f h0)(rn f N)(rn f E)(rn f b)(rn f c)(rn f n)(rn f x)(s 0)(s 1)(rn f L)(rn f v)(s 7)(s 8)(rn f al)(rn f bl)(s 6)(s 5)(rn f gv)(rn f dom)
 (pi(rn f U)(rn f V))Zero(s 10)(s 11)(rn f d)(rn f bg)(rn f fh)st ty old tar loc).
 apply and_intro;[exact(transitivity _ _ _ _ (and_left _ _ _ comp)(and_left _ _ _ match0))|exact(transitivity _ _ _ _ (and_right _ _ _ comp)(and_right _ _ _ match0))].
Qed.
Theorem at_return G X Z P w p A B h0 N E b c n x D t l u m U V a i z j g h d out
 (S:state G X Z P w p A B h0)
 (src0:derives G(inp X Z P w N E b c n x(lam D t)l u m(pi U V)g h))
 (expect:derives G(grades(obs X)N E U V a i z j)):
 ArithmeticDevelopedReturnPrices.prices G p d n u m out i j.
Proof.
 intros K f L v al bl ag bg dom ah bh mv eq view.
 pose(st:=ArithmeticFusedPathDeclarationNestedFunding.lift _ _ _ _ _ _ _ _ _ K f mv S).
 pose proof(mv _ src0)as node;rewrite ArithmeticFusedSelectedIndexedActivation.contents_ren,!ArithmeticBinaryConstructors.binary_rename in node.
 pose proof(mv _ expect)as pair;rewrite ArithmeticRankedLookupInterfaces.grades_ren in pair.
 pose(loc:=ArithmeticFusedSelectedIndexedActivation.physical _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (eq_reflexivity _ _)eq(and_left _ _ _ view)node).
 pose(found:=prices K(ren f X)(rn f Z)(rp f P)(rr f w)(rr f p)(rr f A)(rn f B)(rn f h0)(rn f N)(rn f E)(rn f b)(rn f c)(rn f n)(rn f x)
 (rn f D)(rn f t)(rn f l)L v al bl(rn f out)dom(rn f U)(rn f V)(rn f a)(rn f i)(rn f z)(rn f j)(rn f g)(rn f h)(rn f d)bg bh st loc pair
 (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ view))))).
 apply and_intro;apply symmetry;[exact(and_left _ _ _ found)|exact(and_right _ _ _ found)].
Qed.
End ArithmeticFusedPathDeclarationNestedLocated.
Print Assumptions ArithmeticFusedPathDeclarationNestedLocated.at_return.
