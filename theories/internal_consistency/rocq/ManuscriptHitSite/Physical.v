(** Reindex the original site, including both signed pass children, as
    existential receiver tables are opened. The old classifier cut is
    the fourth original premise of the physical elimination instruction. *)
From Stdlib Require Import List Lia.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptPositiveRouting Require HitTyping Principal Recursion Settings RoundBudget.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptCompactHit Require Children.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticCheckerProgram
 ArithmeticSourceModelWitnesses ArithmeticBinaryConstructors ArithmeticTermTowerBounds ArithmeticModelCarrier ArithmeticFormulaActions.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation act f := (mapped(rn f)).

Lemma move G J f e a h v F L U N x y cf cu c (m:ArithmeticSourceModelWitnesses.extends G J f)
 (site:HitTyping.site G e a h v F L U N x y cf cu c):
 HitTyping.site J(act f e)(act f a)(rn f h)(rn f v)(rn f F)(rn f L)(rn f U)(rn f N)
  (rn f x)(rn f y)(rn f cf)(rn f cu)(rn f c).
Proof.
 destruct site as [whole op arg orig run pf pu link].
 constructor.
 - pose proof(m _ whole)as j;rewrite Recursion.incoming_ren,Principal.cert_ren in j;
   unfold TypingProgram.ap in j;rewrite !ArithmeticBinaryConstructors.binary_rename in j;exact j.
 - pose proof(m _ op)as j;rewrite Recursion.incoming_ren,Principal.product_ren in j;exact j.
 - pose proof(m _ arg)as j;rewrite Recursion.incoming_ren in j;exact j.
 - exact(Principal.orig_ren _ _ _ _ _ m orig).
 - pose proof(m _ run)as j;rewrite Recursion.pass_ren in j;unfold TypingProgram.ap in j;
   rewrite !ArithmeticBinaryConstructors.binary_rename in j;exact j.
 - pose proof(m _ pf)as j;rewrite Recursion.pass_ren in j;exact j.
 - pose proof(m _ pu)as j;rewrite Recursion.pass_ren in j;exact j.
 - pose proof(m _ link)as j;rewrite Recursion.link_ren in j;exact j.
Qed.
Lemma funds_ren e f:rename_formula f(RoundBudget.funding e)=RoundBudget.funding(act f e).
Proof. rewrite <-(RoundBudget.fund_sub e),ArithmeticFormulaActions.rename_subst_formula,RoundBudget.fund_sub;reflexivity. Qed.

Theorem old_cut G e a h v F L U N x y cf cu c B P
 (models:derives G(HitTyping.models e))(fund:derives G(RoundBudget.funding e))
 (site:HitTyping.site G e a h v F L U N x y cf cu c)(raw:derives G(model B P(Succ B)))
 (room:derives G(Le(Children.width(e 20))B)):derives G(fact P(Succ B)Substitute[Zero;a 8;a 6;a 14]).
Proof.
 destruct site as [_ _ _ orig _ _ _ _].
 eapply(ArithmeticModelCarrier.original_fact G(e 2)B(e 3)P);[|exact(Settings.raw G e models)|exact raw|].
 - eapply left_equality;[apply ArithmeticEquality.ArithmeticEquality.symmetry;exact(and_left _ _ _ fund)|].
   eapply transitive;[|exact room];apply ArithmeticTermTowerBounds.height_monotone;lia.
 - exact(Settings.original G e models _ _ (orig 3 _ _ eq_refl)).
Qed.
Print Assumptions old_cut.
