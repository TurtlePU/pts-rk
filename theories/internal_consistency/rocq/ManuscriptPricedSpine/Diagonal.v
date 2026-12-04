(** Recover the classifier Code of the paired operator at a literal
    principal head, and write exactly ERefl on its erased product. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticEquality.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptSourceSix Require SignedRows.
From ManuscriptHitCaller Require Classifier FamilyPath.
From ManuscriptHitFamilies Require Edges.
From ManuscriptDeletionSeed Require SeedRows SeedTyping.
From ManuscriptErasureLifting Require Donor.
From AgreementIntegration Require AgreementRebase.
From ManuscriptArithmeticTyping Require Import ErasureFunctionViews TypingViews GradeInduction TypingRows.
From ManuscriptPricedSpine Require ProductPath.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G x y:=(derives G(Le x y)).
Local Abbreviation raw W R:=(model W R(Succ W)).
Local Abbreviation joint V H W R:=(TypingProgram.model V R(Succ W)H).
Local Opaque ArithmeticTermTowerBounds.iterate.

Lemma write G z R H U P K n key A T y (old:derives G(raw z R))(six:derives G(joint z H z R))
 (dst:derives G(raw U P))(recv:derives G(joint U K U P))(room:le G(it 512 z)U)
 (eq:derives G(Eq A T))(code:derives G(erases z H n T y)):
 derives G(ProductPath.path U K n key A T).
Proof.
 pose(fit:=transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 512 _ _)room).
 pose(right:=AgreementRebase.store _ _ _ _ _ _ _ _ _ _ _ old dst fit six recv fit code).
 pose(left:=transport_input _ _ _ _ _ _ _ _ (eq_reflexivity _ _)(ArithmeticEquality.symmetry _ _ _ eq)right).
 pose(scope:=Edges.scoped G z z H z R U P (reflexive _ _)(reflexive _ _)old six dst room n T y code).
 pose(a:=SignedRows.regs[n;y]).
 assert(fields:Workspace.small G a z).
 { intros [|[|i]];first[exact(Workspace.field _ _ _ _ _ 0 code)|exact(Workspace.field _ _ _ _ _ 2 code)|destruct i;apply zero]. }
 pose proof(Workspace.pay G(codes[Var 0;Var 1])a z ltac:(vm_compute;lia)fields)as size.
 rewrite TypingRows.codes_sub in size.
 assert(fee:le G(SignedRows.price[n;y])U).
 { eapply transitive;[|exact room];change(le G(it 256(codes[n;y]))(it(256+256)z)).
   rewrite ArithmeticTermTowerBounds.iterate_add;apply ArithmeticTermTowerBounds.monotone,size. }
 exact(ProductPath.put _ _ _ _ _ _ _ y y(unary ERefl y)left right(SignedRows.diagonal _ _ _ _ _ _ _ recv scope fee)
 (or_right _ _ _(eq_reflexivity _ _))).
Qed.

Theorem from_typing G z V H W R U P K n D E key s A T g
 (old:derives G(raw W R))(six:derives G(joint V H W R))(dst:derives G(raw U P))(recv:derives G(joint U K U P))
 (v:le G V z)(w:le G W z)(room:le G(FamilyPath.width z)U)
 (typing:derives G(typed V H n D E key s T g))(same:derives G(Eq A T)):
 derives G(ProductPath.path U K n key A T).
Proof.
 pose(S:=FamilyPath.stage z).
 eapply(Donor.aux G S);intros J f m Q L mid six0;rewrite ProductPath.path_ren.
 pose proof(m _ old)as o;rewrite model_rename in o.
 pose proof(m _ six)as h;rewrite model_ren in h.
 pose proof(m _ typing)as row;unfold typed in row;rewrite fact_rename in row.
 pose proof(m _ (FamilyPath.funding _ _ _ _ v w))as pay;cbn [rename_formula]in pay.
 unfold SeedRows.capacity,Workspace.price in pay;rewrite !ArithmeticTermTowerBounds.iterate_rename in pay.
 pose(fdata:=Classifier.at_receiver J _ _ _ _ (rn f S)Q L (rn f n)(rn f D)(rn f E)(rn f key)(rn f s)(rn f T)(rn f g)
   o h mid six0 pay row).
 eapply(SeedTyping.read _ _ _ _ _ fdata);intros I j mv y _ c;rewrite ProductPath.path_ren.
 pose proof(mv _ mid)as r;rewrite model_rename in r;pose proof(mv _ six0)as si;rewrite model_ren in si.
 pose proof(mv _ (m _ dst))as d;rewrite !model_rename in d;pose proof(mv _ (m _ recv))as target;rewrite !model_ren in target.
 pose proof(mv _ (m _ (FamilyPath.after _ _ _ room)))as fee;cbn [rename_formula]in fee.
 rewrite !ArithmeticTermTowerBounds.iterate_rename in fee.
 apply(write I (rn j(rn f S)) _ _ _ _ _ _ _ _ _ y r si d target);[unfold S,FamilyPath.stage;rewrite !ArithmeticTermTowerBounds.iterate_rename;exact fee|
 exact(mv _ (m _ same))|exact c].
Qed.
Print Assumptions from_typing.
