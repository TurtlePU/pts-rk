(** Write an actual signed edge from the principal family to the caller
    codomain. Literal equality uses the old operator typing to construct
    the missing codomain Code. The projected case copies all three rows. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticEquality.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction ErasureFunctionViews.
From ManuscriptErasureLifting Require Donor.
From ManuscriptDeletionSeed Require SeedRows.
From ManuscriptHitGeneration Require Family.
From ManuscriptHitCommon Require Edge.
From ManuscriptHitFamilies Require Edges Receive.
From AgreementIntegration Require AgreementProductView AgreementRebase.
From ManuscriptHitCaller Require Classifier CallerCodomain.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation raw W R:=(model W R(Succ W)).
Local Abbreviation six V H W R:=(TypingProgram.model V R(Succ W)H).
Definition stage:=it 514.
Definition width:=it 1026.
Lemma funding G V W z (v:le G V z)(w:le G W z):le G(SeedRows.capacity(Add V W))(stage z).
Proof.
 unfold SeedRows.capacity,Workspace.price,stage;rewrite <-ArithmeticTermTowerBounds.iterate_add.
 change(le G(it 512(Add V W))(it(512+2)z));rewrite ArithmeticTermTowerBounds.iterate_add.
 apply ArithmeticTermTowerBounds.monotone;exact(ArithmeticTermTowerBounds.sum_bound _ _ _ _ v w).
Qed.
Lemma after G z U(room:le G(width z)U):le G(it 512(stage z))U.
Proof. unfold stage;rewrite <-ArithmeticTermTowerBounds.iterate_add;exact room. Qed.
Lemma include_stage G z U(room:le G(width z)U):le G(stage z)U.
Proof. exact(transitive _ _ _ _(ArithmeticTermTowerBounds.increasing 512 _ _)(after _ _ _ room)). Qed.

Lemma reflexive_path G z V H W R U P X K n C E c f a b A D B g
 (old:derives G(raw W R))(joint:derives G(six V H W R))(dst:derives G(raw U P))(recv:derives G(six X K U P))
 (v:le G V z)(w:le G W z)(uw:le G(width z)U)(xw:le G(width z)X)
 (op:derives G(typed V H n C E c f(prod a b A D)g))(same:derives G(Eq B D)):
 derives G(Edge.path X K(Succ n)B D).
Proof.
 eapply(Donor.aux G(stage z));intros J h m Q L mid six0;rewrite Edge.path_ren.
 pose proof(m _ old)as o;rewrite model_rename in o.
 pose proof(m _ joint)as s;rewrite model_ren in s.
 pose proof(m _ op)as row;unfold typed in row;rewrite fact_rename in row;cbn [map]in row;rewrite AgreementProductView.product_ren in row.
 pose proof(m _ (funding G V W z v w))as pay;cbn [rename_formula]in pay.
 unfold SeedRows.capacity,Workspace.price in pay;rewrite !ArithmeticTermTowerBounds.iterate_rename in pay.
 pose(cod:=Classifier.codomain _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ o s mid six0 pay row).
 eapply(CallerCodomain.read _ _ _ _ _ _ cod);intros I j mv d code;rewrite Edge.path_ren.
 pose proof(mv _ mid)as r;rewrite model_rename in r;pose proof(mv _ six0)as h0;rewrite model_ren in h0.
 pose proof(mv _ (m _ dst))as dest;rewrite !model_rename in dest.
 pose proof(mv _ (m _ recv))as target;rewrite !model_ren in target.
 pose(q:=rn j(rn h(stage z))).
 assert(space:le I(it 512 q)(rn j(rn h U))).
 { pose proof(mv _ (m _ (after _ _ _ uw)))as t;cbn [rename_formula]in t;rewrite !ArithmeticTermTowerBounds.iterate_rename in t;exact t. }
 assert(typing_space:le I(it 512 q)(rn j(rn h X))).
 { pose proof(mv _ (m _ (after _ _ _ xw)))as t;cbn [rename_formula]in t;rewrite !ArithmeticTermTowerBounds.iterate_rename in t;exact t. }
 pose(lift:=AgreementRebase.store I _ _ _ _ _ _ _ _ _ _ r dest
 (mv _ (m _ (include_stage _ _ _ uw)))h0 target(mv _ (m _ (include_stage _ _ _ xw)))code).
 pose(path:=Edges.path I q q _ q _ _ _ _ _ (reflexive _ _)(reflexive _ _) r h0 dest target space typing_space
  _ _ _ _ code(Edges.equal _ _ _ _ _ _ (eq_reflexivity _ _))).
 pose(left:=transport_input _ _ _ _ _ _ _ _ (eq_reflexivity _ _)(symmetry _ _ _ (mv _ (m _ same)))lift).
 exact(Receive.package _ _ _ _ _ _ _ _ left lift path).
Qed.

Theorem from_comparison G z V H W R Pw Pr Pv Ph U P X K n C E c f a b A D B g
 (old:derives G(raw W R))(joint:derives G(six V H W R))
 (original:derives G(raw Pw Pr))(projected:derives G(six Pv Ph Pw Pr))
 (dst:derives G(raw U P))(recv:derives G(six X K U P))
 (v:le G V z)(w:le G W z)(pw:le G Pw U)(pv:le G Pv X)(uw:le G(width z)U)(xw:le G(width z)X)
 (op:derives G(typed V H n C E c f(prod a b A D)g))(choice:derives G(Family.comparison Pv Ph n B D)):
 derives G(Edge.path X K(Succ n)B D).
Proof.
 eapply or_elim;[exact choice| |].
 - eapply(reflexive_path _ z V H W R U P X K n C E c f a b A D B g);first[apply here|apply under;assumption].
 - eapply(Family.open_signed _ _ _ _ _ _ _ (here _ _)).
   intros J h m x y e l r s;rewrite Edge.path_ren.
   pose proof(m _ (under _ _ _ original))as ro;pose proof(m _ (under _ _ _ dst))as rd;rewrite model_rename in ro,rd.
   pose proof(m _ (under _ _ _ projected))as so;pose proof(m _ (under _ _ _ recv))as sd;rewrite model_ren in so,sd.
   pose(copy:=fun k xs=>AgreementRebase.store J _ _ _ _ _ _ _ _ k xs ro rd (m _ (under _ _ _ pw))so sd(m _ (under _ _ _ pv))).
   exact(Edge.put J _ _ _ _ _ x y e(copy _ _ l)(copy _ _ r)(copy _ _ s)).
Qed.
Print Assumptions from_comparison.
