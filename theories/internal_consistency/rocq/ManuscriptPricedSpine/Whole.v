(** Extract the principal body and a single comparison of its entire
    product with the caller product.  Projecting fields is a subsequent
    operation on this signed proof. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticEquality ArithmeticBinaryConstructors.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require Workspace GradeDispatch.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction ErasureFunctionViews.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptPositiveDescent Require HeadGrade.
From ManuscriptPrincipalLambda Require Body.
From ManuscriptConvertedOperator Require Spine Path.
From ManuscriptHitCaller Require FamilyPath.
From ManuscriptPricedSpine Require ProductPath Diagonal.
From AgreementIntegration Require AgreementRebase.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation act:=ErasureFunctionViews.acted.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation raw W R:=(model W R(Succ W)).
Local Abbreviation joint V H W R:=(TypingProgram.model V R(Succ W)H).
Local Abbreviation le G a b:=(derives G(Le a b)).
Local Abbreviation L:=and_left. Local Abbreviation R:=and_right.
Local Opaque ArithmeticTermTowerBounds.iterate.

Lemma comparison G e z U P K key T B x y t
 (models:derives G(Path.resources e))(dst:derives G(raw U P))(recv:derives G(joint U K U P))
 (v:le G(e 0)z)(w:le G(e 2)z)(room:le G(FamilyPath.width z)U)(table_room:le G(e 15)U)
 (typing:derives G(typed(e 0)(e 1)(e 6)(e 7)(e 8)key(HeadGrade.subject e)T(e 9)))
 (selected:derives G(Path.evidence e key B T x y t)):
 derives G(ProductPath.path U K(e 6)key(Path.principal e B)T).
Proof.
 pose(orig:=L _ _ _(R _ _ _ models));pose(old:=L _ _ _(L _ _ _ models)).
 eapply(GradeDispatch.either _ _ _ _ selected);intros J lift eq.
 - exact(Diagonal.from_typing J z _ _ _ _ U P K _ _ _ key _ _ _ _ (lift _ orig)(lift _ old)(lift _ dst)
   (lift _ recv)(lift _ v)(lift _ w)(lift _ room)(lift _ typing)eq).
 - pose(m:=lift _ models);pose(fit:=transitive _ _ _ _ (lift _ w)
   (transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 1026 J z)(lift _ room))).
   pose(copy:=fun k s=>AgreementRebase.store J _ _ _ _ _ _ _ _ k s(lift _ orig)(lift _ dst)fit
   (L _ _ _(R _ _ _(R _ _ _ m)))(lift _ recv)(lift _ table_room)).
   pose(rows:=R _ _ _ eq).
   exact(ProductPath.put _ _ _ _ _ _ _ x y t
    (copy _ _ (Path.copy _ _ _ _ m(L _ _ _ rows)))
    (copy _ _ (Path.copy _ _ _ _ m(L _ _ _(R _ _ _ rows))))
    (copy _ _ (R _ _ _(R _ _ _ rows)))(or_left _ _ _(L _ _ _ eq))).
Qed.

Theorem from_pair G e key a b C D cap z U P K Z
 (models:derives G(Path.resources e))(dst:derives G(raw U P))(recv:derives G(joint U K U P))
 (v:le G(e 0)z)(w:le G(e 2)z)(room:le G(FamilyPath.width z)U)(table_room:le G(e 15)U)
 (operator:derives G(CertificateLabels.paired(e 4)(e 5)(e 0)(e 1)(e 6)(e 7)(e 8)key
 (HeadGrade.subject e)(HeadGrade.label e)(prod a b C D)(e 9)))
 (key_size:le G key cap)(caller_size:le G(prod a b C D)cap)
 (use:forall J f,moves G J f->forall B i j k,derives J(Body.stored(act f e)(rn f key)B i j k)->
 le J(Path.principal(act f e)B)(rn f cap)->
 derives J(ProductPath.path(rn f U)(rn f K)(rn f(e 6))(rn f key)(Path.principal(act f e)B)
 (prod(rn f a)(rn f b)(rn f C)(rn f D)))->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(Spine.at_bound _ _ _ _ _ _ models operator key_size caller_size).
 intros J f m B i j k x y t body left ev.
 pose proof(m _ models)as mm;rewrite Path.resources_ren in mm.
 pose proof(m _ dst)as r;rewrite model_rename in r;pose proof(m _ recv)as s;rewrite model_ren in s.
 pose proof(m _ room)as fee;cbn [rename_formula]in fee;unfold FamilyPath.width in fee;rewrite ArithmeticTermTowerBounds.iterate_rename in fee.
 pose proof(m _ (and_left _ _ _ operator))as op;unfold typed in op;rewrite fact_rename in op;cbn[map] in op.
 unfold HeadGrade.subject,lam in op;rewrite ArithmeticBinaryConstructors.binary_rename,Body.prod_ren in op.
 rewrite Body.prod_ren in ev.
 exact(use J f m B i j k body left(comparison J(act f e)(rn f z)(rn f U)(rn f P)(rn f K)(rn f key)_ B x y t
   mm r s(m _ v)(m _ w)fee(m _ table_room)op ev)).
Qed.
Print Assumptions from_pair.
