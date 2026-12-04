(** Open the compact rewrite at its unique chosen typing witness. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticSourceModelWitnesses ArithmeticTermTowerBounds ArithmeticArgumentPruning.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptPassCertificateCost Require Rewrite Nested Double.
From ManuscriptDeletionWalk Require FamilyCut.
From ManuscriptArithmeticTyping Require TypingViews GradeInduction.
From ManuscriptCompactHit Require Prepared.
From ManuscriptReachRoot Require Layout Test Entry.
From ManuscriptReachDeletion Require Contract.
From ManuscriptReachOperand Require Concrete.
From ManuscriptPricedDeletion Require Select Leaves SmallTable.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation moves:=ArithmeticSourceModelWitnesses.extends.
Local Opaque ArithmeticTermTowerBounds.iterate.
Definition pair (p a:env) q:=CertificateLabels.paired(p 16)(p 17)(p 14)(p 15)
 (a 0)(a 1)(a 2)q(a 13)(a 14)(a 15)(a 9).
Lemma output_ren p a B F X S f:rename_formula f(SmallTable.output p a B F X S)=
 SmallTable.output(act f p)(act f a)(rn f B)(rn f F)(rn f X)(rn f S).
Proof. unfold SmallTable.output;rewrite Contract.written_ren;reflexivity. Qed.
Lemma move G J f F X S B arg body d h (m:moves G J f)(b:SmallTable.budget G F X S B arg body d h):
 SmallTable.budget J(rn f F)(rn f X)(rn f S)(rn f B)(rn f arg)(rn f body)(rn f d)(rn f h).
Proof.
 destruct b as [table fee lim base operand source];constructor.
 - pose proof(m _ table)as M;rewrite Rewrite.table_ren in M;exact M.
 - pose proof(m _ fee)as R;cbn [rename_formula]in R;rewrite ArithmeticTermTowerBounds.iterate_rename in R;exact R.
 - pose proof(m _ lim)as R;cbn [rename_formula]in R;rewrite ArithmeticTermTowerBounds.iterate_rename in R;exact R.
 - exact(m _ base).
 - exact(m _ operand).
 - exact(m _ source).
Qed.
Theorem read G p a B F X S0 d h Z (paid:SmallTable.budget G F X S0 B(a 10)(a 5)d h)
 (got:derives G(SmallTable.output p a B F X S0))
 (use:forall J f,moves G J f->forall q,derives J(pair(act f p)(act f a)q)->
 derives J(Rewrite.row(rn f X)(rn f S0)(rn f B)(rn f(a 10))(rn f(a 5))q)->
 le J q(Double.ceiling(Double.score(rn f d)(rn f h)))->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply ex_elim;[exact got|].
 match goal with |-derives (?A :: ?L) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G A);
    pose(out:=and_right _ _ _(here L A)) end.
 pose(tp:=and_left _ _ _ out);pose(tr:=and_right _ _ _ out).
 destruct(move _ _ _ _ _ _ _ _ _ _ _ m paid)as [tab fee lim base op src].
 apply(use _ S m(Var 0)tp tr).
 exact(Nested.accepted _ _ _ _ _ _ _ _ _ tab tr base op src).
Qed.

Theorem from_rows G p next a k tail B bound F X S d h (bank:Prepared.bank G p next)
 (window:le G(p 20)(p 21))(body:derives G(Layout.body p a))(old:derives G(Entry.old_operand p a))
 (operand:derives G(Layout.operand p a))(cs:derives G(Entry.raw_cut p(a 11)(a 6)(a 13)))
 (cm:derives G(Entry.raw_cut p(a 12)(a 7)(a 14)))(ct:derives G(Entry.raw_cut p(a 11)(a 8)(a 15)))
 (shape:derives G(Eq(a 5)(unary(Leaves.tag k)tail)))
 (depth:le G(a 0)bound)(full:le G(a 13)bound)(donor:le G(it 512 bound)(p 12))
 (subject:le G(a 13)B)(marks:le G(a 14)B)(classifier:le G(a 15)B)(small:le G F(p 21))
 (paid:SmallTable.budget G F X S B(a 10)(a 5)d h):derives G(SmallTable.output p a B F X S).
Proof.
 eapply(FamilyCut.read _ _ _ _ _ _ (Select.operand_code G p next a bank old));intros J f m z code;rewrite output_ren.
 pose(tables:=Concrete.move_bank _ _ _ _ _ m bank).
 pose proof(m _ body)as b;rewrite Contract.body_ren in b.
 pose proof(m _ operand)as u;rewrite Contract.operand_ren in u.
 pose proof(m _ old)as o;unfold Entry.old_operand,GradeInduction.typed in o;rewrite fact_rename in o.
 pose proof(m _ cs)as s;pose proof(m _ cm)as l;pose proof(m _ ct)as c;
 unfold Entry.raw_cut in s,l,c;rewrite fact_rename in s,l,c.
 pose(check:=Entry.from_compact J(act f p)(rn f next)(act f a)tables(m _ window)b o u s l c).
 pose proof(m _ shape)as key;cbn [rename_formula]in key;rewrite ArithmeticArgumentPruning.unary_rename in key.
 pose proof(m _ donor)as fee;cbn[rename_formula]in fee;rewrite ArithmeticTermTowerBounds.iterate_rename in fee.
 exact(SmallTable.select J(act f p)(rn f next)(act f a)k(rn f tail)(rn f B)(rn f bound)z
 (rn f F)(rn f X)(rn f S)(rn f d)(rn f h)tables check key code(m _ depth)(m _ full)fee(m _ subject)(m _ marks)(m _ classifier)
 (m _ small)(move _ _ _ _ _ _ _ _ _ _ _ m paid)).
Qed.
Print Assumptions read.
