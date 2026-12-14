(** Recover exact physical premises into the same prescribed raw and six
    tables. Both receivers are priced on the visible fields alone. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticAdditionOrder ArithmeticAdditionCancellation
 ArithmeticTermTowerBounds ArithmeticCallBounds ArithmeticCallEnvelope ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticExponentLaws.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews ErasureFunctionViews.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticDecoration Require Storage.
From ManuscriptErasureLifting Require Compact Donor Rebase Numbers.
From ManuscriptPhysicalSigned Require SmallReceiver.
From AgreementIntegration Require AgreementRebase.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation md W R:=(model W R(Succ W)).
Local Abbreviation joint V H W R:=(TypingProgram.model V R(Succ W)H).
Definition width B:=it 290 B.
Definition output B:=it 32 B.

Lemma erasure G V H W R U P S K B n t y
 (raw:derives G(md W R))(old:derives G(joint V H W R))
 (dst:derives G(md U P))(six:derives G(joint S K U P))
 (ru:derives G(Le(width B)U))(rs:derives G(Le(width B)S))
 (dn:derives G(Le n B))(dt:derives G(Le t B))(c:derives G(erases V H n t y)):
 derives G(And(erases S K n t y)(Storage.paid t y)).
Proof.
 pose(b:=Add B B);pose(e:=fun i=>nth i[V;H;W;R;b;U;P;S;K]Zero).
 assert(fit:derives G(Le(Donor.width b)(width B))).
 { eapply transitive;[apply Donor.width_height|].
   change(derives G(Le(it 288 b)(it(288+2)B)));rewrite ArithmeticTermTowerBounds.iterate_add.
   apply ArithmeticTermTowerBounds.monotone,ArithmeticTermTowerBounds.sum_bound;apply reflexive. }
 exact(Compact.same G e n t y (and_intro _ _ _ old(and_intro _ _ _ raw(and_intro _ _ _ dst(and_intro _ _ _ six
 (and_intro _ _ _ (transitive _ _ _ _ fit ru)(transitive _ _ _ _ fit rs))))))
 (ArithmeticAdditionOrder.monotone _ _ _ _ _ dn dt)c).
Qed.
Theorem code G V H W R U P S K B n t y
 (raw:derives G(md W R))(old:derives G(joint V H W R))(dst:derives G(md U P))(six:derives G(joint S K U P))
 (ru:derives G(Le(width B)U))(rs:derives G(Le(width B)S))
 (dn:derives G(Le n B))(dt:derives G(Le t B))(c:derives G(erases V H n t y)):derives G(erases S K n t y).
Proof. exact(and_left _ _ _(erasure _ _ _ _ _ _ _ _ _ _ _ _ _ raw old dst six ru rs dn dt c)). Qed.
Lemma output_bound G B t y(dt:derives G(Le t B))(paid:derives G(Storage.paid t y)):derives G(Le y(output B)).
Proof.
 pose proof(ArithmeticTermTowerBounds.expression_bound(Rebase.ceiling(Var 0))G(fun _=>B)B(fun _=>reflexive _ _))as bill.
 unfold Rebase.ceiling,Storage.exponent in bill;cbn[subst_term]in bill;rewrite ArithmeticNaturalTotality.ambient_subst in bill.
 eapply transitive;[exact(Rebase.paid_bound _ _ _ _ dt paid)|];eapply transitive;[exact bill|apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia].
Qed.
Theorem signed G V H W R U P S K B n e x y
 (raw:derives G(md W R))(old:derives G(joint V H W R))(dst:derives G(md U P))(six:derives G(joint S K U P))
 (ru:derives G(Le(width B)U))(rs:derives G(Le(width B)S))
 (dn:derives G(Le n B))(de:derives G(Le e B))(tr:derives G(fact H(Succ V)Tree[n;e;x;y])):
 derives G(fact K(Succ S)Tree[n;e;x;y]).
Proof.
 assert(fee:derives G(Le(it 189(it 2 B))(width B))).
 { rewrite <-ArithmeticTermTowerBounds.iterate_add;apply ArithmeticTermTowerBounds.height_monotone;lia. }
 eapply(SmallReceiver.bank G true V H W R n e x y (it 2 B)(width B)_ raw old tr
 (ArithmeticTermTowerBounds.sum_bound _ _ _ _ dn de)fee).
 intros J f m W0 R0 V0 H0 raw0 six0 wr sr row;rewrite fact_rename.
 pose proof(m _ dst)as D;rewrite model_rename in D;pose proof(m _ six)as M;rewrite model_ren in M.
 exact(AgreementRebase.store _ _ _ _ _ _ _ _ _ _ _ raw0 D(transitive _ _ _ _ wr(m _ ru))six0 M
 (transitive _ _ _ _ sr(m _ rs))row).
Qed.
Theorem number G W R U P B a i(raw:derives G(md W R))(dst:derives G(md U P))(ru:derives G(Le(width B)U))
 (lim:derives G(Le a B))(num:derives G(fact R(Succ W)Natural[a;i])):derives G(fact P(Succ U)Natural[a;i]).
Proof. eapply Rebase.natural;[exact raw|exact dst| |exact lim|exact num].
 eapply transitive;[|exact ru];apply ArithmeticTermTowerBounds.height_monotone;lia. Qed.
Theorem number_value G W R U P B a i(raw:derives G(md W R))(dst:derives G(md U P))(ru:derives G(Le(width B)U))
 (lim:derives G(Le i B))(num:derives G(fact R(Succ W)Natural[a;i])):derives G(fact P(Succ U)Natural[a;i]).
Proof.
 pose(h:=Numbers.envelope _ _ _ _ _ raw num).
 assert(paid:derives G(Storage.paid i a)).
 { eapply ArithmeticCallEnvelope.enlarge;[apply ArithmeticCallBounds.forget_successor,ArithmeticExponentLaws.lower|exact h]. }
 eapply(Rebase.natural _ (output B) _ _ _ _ _ _ raw dst);[|exact(output_bound _ _ _ _ lim paid)|exact num].
 unfold Workspace.price,output;rewrite <-ArithmeticTermTowerBounds.iterate_add.
 eapply transitive;[|exact ru];apply ArithmeticTermTowerBounds.height_monotone;lia.
Qed.
Print Assumptions code.
Print Assumptions signed.
Print Assumptions number_value.
