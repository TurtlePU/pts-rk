(** Install the operand at the principal domain with one symmetry and
    one conversion. The numerical bound concerns the key actually stored. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticTermTowerBounds.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews ErasureFunctionViews.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptReachSetup Require Models.
From ManuscriptHitCommon Require Receiver.
From ManuscriptFiringDomain Require Operand.
From ManuscriptArithmeticEquations Require EquationProgram.
From ManuscriptPassPreservation Require EquationStorage.
From ManuscriptPassJoins Require CertificateJoin.
From AgreementIntegration Require AgreementRebase.
From ManuscriptPricedErasure Require Price.
From ManuscriptPassCertificateCost Require Double.
From ManuscriptArithmeticDecoration Require Storage.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation Q:=Double.ceiling.
Local Abbreviation le G a b:=(derives G(Le a b)).
Local Abbreviation paired:=CertificateLabels.paired.
Definition key C A q p:=CertificateJoin.conversion_code C A q(unary ESym p).
Definition syntax:=Price.unary0 CConversion(Price.cell(Price.slot 0)(Price.cell(Price.slot 1)
 (Price.cell(Price.slot 2)(Price.cell(Price.unary0 ESym(Price.slot 3))(Price.tagged GEmpty))))).
Definition height:=Storage.steps 45.
Lemma charge G h C A q p(c:le G C(Q h))(a:le G A(Q h))(arg:le G q(Q h))(signed:le G p(Q h)):
 le G(key C A q p)(Q(height h)).
Proof.
 apply(Price.bound G(fun _=>0)syntax(fields[C;A;q;p](fun _=>Zero))h).
 intros [|[|[|[|i]]]];first[exact c|exact a|exact arg|exact signed|destruct i;apply zero].
Qed.

Theorem write G W R V H L K T O X N U P S M z n D E c s h C A i aa cc t
 (old:Models.models G W R V H L K)(orig:derives G(model T O(Succ T)))(projected:derives G(TypingProgram.model X O(Succ T)N))
 (dst:Receiver.worlds G U P S M)(sizes:Receiver.covers G W V L z)(wt:le G T z)(wx:le G X z)(room:le G(Workspace.price z)U)
 (arg:derives G(paired L K V H n D E c s h C i))(principal:derives G(erases X N n A aa))
 (caller:derives G(erases X N n C cc))(edge:derives G(fact N(Succ X)Tree[n;t;aa;cc])):
 derives G(paired U M U S n D E(key C A c t)s h A i).
Proof.
 pose(fit:=transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 G z)room).
 pose(here:=Receiver.pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ old dst (Receiver.larger _ _ _ _ _ _ sizes fit)arg).
 pose(copy:=fun k xs=>AgreementRebase.store G _ _ _ _ _ _ _ _ k xs orig(Models.raw dst)(transitive _ _ _ _ wt fit)
   projected(Models.six dst)(transitive _ _ _ _ wx fit)).
 pose(a:=fields[n;D;E;c;s;h;C;A;i;t](fun _=>Zero)).
 pose(ty:=and_left _ _ _ arg);pose(mk:=and_right _ _ _ arg).
 assert(sm:Workspace.small G a z).
 { intros [|[|[|[|[|[|[|[|[|[|j]]]]]]]]]];first[exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 0 ty)(Receiver.typing_width sizes))|
 exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 1 ty)(Receiver.typing_width sizes))|
 exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 2 ty)(Receiver.typing_width sizes))|
 exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 3 ty)(Receiver.typing_width sizes))|
 exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 4 ty)(Receiver.typing_width sizes))|
 exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 1 mk)(Receiver.label_width sizes))|
 exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 5 ty)(Receiver.typing_width sizes))|
 exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 1 principal)wx)|
 exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 6 ty)(Receiver.typing_width sizes))|
 exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 1 edge)wx)|destruct j;apply zero]. }
 pose(reg:=fields[n;t;aa;cc](fun _=>Zero)).
 assert(small:Workspace.small G reg z).
 { intros [|[|[|[|j]]]];first[exact(sm 0)|exact(sm 9)|exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 2 principal)wx)|
 exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 2 caller)wx)|destruct j;apply zero]. }
 pose(sym:=fst(EquationStorage.store G U P(Succ U)S z EquationProgram.sym reg(Models.six dst)small room
  (and_intro _ _ _ (copy _ _ edge)(eq_reflexivity _ _))(eq_reflexivity _ _))).
 exact(CertificateJoin.conversion _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Models.six dst)(Models.labels dst)(reflexive _ _)
 here(copy _ _ caller)(copy _ _ principal)sym(transitive _ _ _ _ (Operand.price G Operand.typing a z sm)room)
 (transitive _ _ _ _ (Operand.price G Operand.marks a z sm)room)).
Qed.
Print Assumptions charge.
Print Assumptions write.
