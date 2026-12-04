(** Make the witness choice while rerunning the physical leaf. The old
    workspace and its credit clocks can be arbitrarily larger than B. *)
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticTermTowerBounds ArithmeticArgumentPruning.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingViews ErasureFunctionViews.
From ManuscriptDeletionWalk Require Import Invariant Services.
From ManuscriptDeletionWalk Require FamilyCut.
From ManuscriptCompactHit Require Prepared.
From ManuscriptReachRoot Require Layout Test Entry.
From ManuscriptReachDeletion Require Contract.
From ManuscriptReachOperand Require Root Guard Standalone.
From ManuscriptReachSetup Require Endpoint.
From ManuscriptPassCertificateCost Require Double Nested Rewrite.
From ManuscriptPricedDeletion Require Tight Leaves.
Import StructuralCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Opaque ArithmeticTermTowerBounds.iterate.
Definition written p a B:=Contract.written(Tight.params p B Zero Zero Zero)a.
Lemma written_ren p a B f:rename_formula f(written p a B)=written(act f p)(act f a)(rn f B).
Proof. unfold written;rewrite Contract.written_ren;reflexivity. Qed.

Theorem at_code G p next a k tail B limit z (bank:Prepared.bank G p next)(check:Test.checked G p a)
 (shape:derives G(Eq(a 5)(unary(Leaves.tag k)tail)))
 (code:derives G(erases(p 14)(p 15)(a 0)(a 11)z))
 (depth:le G(a 0)limit)(full:le G(a 13)limit)(donor:le G(it 512 limit)(p 12))
 (base:le G B(Double.ceiling(p 20)))(subject:le G(a 13)B)(marks:le G(a 14)B)(classifier:le G(a 15)B):
 derives G(written p a B).
Proof.
 pose(q:=Tight.params p B tail limit z);pose(x:=Layout.coords a);pose(w:=Layout.request p a).
 destruct check as [judgment req bounds prior].
 assert(held:derives G(Leaves.guard k q x w)).
 { destruct k;[exact shape|exact shape|exact(and_intro _ _ _ shape(and_intro _ _ _ code
   (and_intro _ _ _ depth(and_intro _ _ _ full donor))))]. }
 exact(Leaves.run k G q x w(Prepared.fixed _ _ _ bank)(Prepared.old_six _ _ _ bank)judgment
  (eq_reflexivity _ _)bounds held(Tight.input _ _ _ _ _ _ _ _ req base subject marks classifier)).
Qed.

Lemma operand_code G p next a (bank:Prepared.bank G p next)(old:derives G(Entry.old_operand p a)):
 derives G(FamilyCut.has(p 14)(p 15)(a 0)(a 11)).
Proof.
 eapply(Standalone.start G p next _ _ _ _ _ _ _ _ bank old).
 intros J f m P Q;cbv zeta;intros installed donor;rewrite FamilyCut.has_ren.
 pose(q:=Root.install(act f p)P Q).
 pose(w:=Layout.request q(act f a)).
 eapply(Guard.use J q(fun _=>Zero)w _ (Prepared.ready _ _ _ installed) donor).
 intros I g l z [[row bound] erased];rewrite FamilyCut.has_ren.
 exact(FamilyCut.put _ _ _ _ _ z row).
Qed.

Theorem from_rows G p next a k tail B limit (tables:Prepared.bank G p next)(window:le G(p 20)(p 21))
 (body:derives G(Layout.body p a))(old:derives G(Entry.old_operand p a))(operand:derives G(Layout.operand p a))
 (cs:derives G(Entry.raw_cut p(a 11)(a 6)(a 13)))(cm:derives G(Entry.raw_cut p(a 12)(a 7)(a 14)))
 (ct:derives G(Entry.raw_cut p(a 11)(a 8)(a 15)))(shape:derives G(Eq(a 5)(unary(Leaves.tag k)tail)))
 (depth:le G(a 0)limit)(full:le G(a 13)limit)(donor:le G(it 512 limit)(p 12))
 (base:le G B(Double.ceiling(p 20)))(subject:le G(a 13)B)(marks:le G(a 14)B)(classifier:le G(a 15)B):
 derives G(written p a B).
Proof.
 eapply(FamilyCut.read _ _ _ _ _ _ (operand_code G p next a tables old));intros J f m z code;rewrite written_ren.
 pose(bank:=ManuscriptReachOperand.Concrete.move_bank _ _ _ _ _ m tables).
 pose proof(m _ body)as b;rewrite Contract.body_ren in b.
 pose proof(m _ operand)as u;rewrite Contract.operand_ren in u.
 pose proof(m _ old)as o;unfold Entry.old_operand,GradeInduction.typed in o;rewrite fact_rename in o.
 pose proof(m _ cs)as s;pose proof(m _ cm)as h;pose proof(m _ ct)as c;
 unfold Entry.raw_cut in s,h,c;rewrite fact_rename in s,h,c.
 pose(check:=Entry.from_compact J(act f p)(rn f next)(act f a)bank(m _ window)b o u s h c).
 pose proof(m _ shape)as key;cbn [rename_formula]in key;rewrite ArithmeticArgumentPruning.unary_rename in key.
 pose proof(m _ donor)as fee;cbn[rename_formula]in fee;rewrite ArithmeticTermTowerBounds.iterate_rename in fee.
 exact(at_code J(act f p)(rn f next)(act f a)k(rn f tail)(rn f B)(rn f limit)z bank check key code
  (m _ depth)(m _ full)fee(m _ base)(m _ subject)(m _ marks)(m _ classifier)).
Qed.
Print Assumptions from_rows.
