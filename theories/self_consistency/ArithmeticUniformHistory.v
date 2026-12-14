(** Internal descent on every digit of the original coded pass history.
    Its scoped stamp lives in the same observer family at all indices. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCallBounds ArithmeticRankedOccurrenceInduction ArithmeticUniformStampObservers ArithmeticUniformSweepSite ArithmeticUniformSweepProvenance ArithmeticUniformHistoryStamp ArithmeticRankedHistoryDescent ArithmeticNormalHistorySyntax ArithmeticParallelPassObservation ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticUniformHistory.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation live:=ArithmeticUniformHistoryStamp.live.
Local Abbreviation rules:=ArithmeticUniformSweepProvenance.rules.
Local Abbreviation supplied:=ArithmeticUniformSweepSite.supplied.
Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history.
Definition fixed (e:fs) i:=e (13+i).
Definition pass (e:fs) (i:nat):=match i with 0=>e 0|1=>e 6|2=>e 7|3=>e 9|4=>e 10|5=>e 1|6=>e 11|_=>e 12 end.
Definition config (p q:fs) n H len u g (i:nat):=match i with 0=>q 0|1=>q 5|2=>n|3=>H|4=>len|5=>u|6=>q 1|7=>q 2|8=>g|9=>q 3|10=>q 4|11=>q 6|12=>q 7|_=>p (i-13) end.
Definition motive A:=ArithmeticRankedOccurrenceInduction.Motive (fun e d n t _ g _=>live A (fixed e) d n t g)
 (fun e d n t _ g _=>ArithmeticUniformHistoryStamp.live_bounded A (fixed e) d n t g)
 (fun e z d n t _ g _ E=>ArithmeticUniformHistoryStamp.live_ext A (fixed e) (fixed z) d n t g (fun i=>E(13+i)))
 (fun e d n t _ g _ f=>ArithmeticUniformHistoryStamp.live_ren A (fixed e) d n t g f)
 (fun e d n t _ g _ f=>ArithmeticUniformHistoryStamp.live_sub A (fixed e) d n t g f).
Definition rule G A e (laws:rules A) (U:derives G (supplied (fixed e) (pass e) (e 4))) (C:derives G (ArithmeticUniformSweepSite.allowed A (fixed e) (pass e))):ArithmeticRankedHistoryDescent.rule G (motive A) e.
Proof.
 intros K f m d t u B _ _ edge L;pose proof (m _ U) as M;rewrite ArithmeticUniformSweepSite.supplied_ren in M.
 eapply (ArithmeticUniformHistoryStamp.advance K A (fixed (ren f e)) (pass (ren f e)) d (rn f (e 2)) t u (rn f (e 8)) laws);[|pose proof (m _ C) as c;rewrite ArithmeticUniformSweepSite.allowed_ren in c;exact c|exact L|apply or_right;exact edge].
 apply and_intro;[eapply and_left;exact M|apply and_intro;[eapply and_left;eapply and_right;exact M|apply and_intro;[|do 3 eapply and_right;exact M]]].
 eapply transitive;[apply ArithmeticCallBounds.forget_successor;exact B|eapply and_left;do 2 eapply and_right;exact M].
Defined.
Lemma fixed_slot p q n H len u g i:fixed (config p q n H len u g) i=p i.
Proof. unfold fixed,config;cbn;rewrite Nat.sub_0_r;reflexivity. Qed.
Theorem descend G A p q n t u len H g (laws:rules A) (U:derives G (supplied p q len)) (C:derives G (ArithmeticUniformSweepSite.allowed A p q)) (T:derives G (live A p len n t g))
 (O:derives G (hist (q 0) (q 5) n t u len H)):derives G (live A p Zero n u g).
Proof.
 pose (e:=config p q n H len u g);rewrite <-(ArithmeticUniformHistoryStamp.live_ext A (fixed e) p Zero n u g (fixed_slot p q n H len u g)).
 eapply (ArithmeticRankedHistoryDescent.descend G (motive A) e t);[eapply rule;[exact laws|exact U|]|exact O|].
 - unfold ArithmeticUniformSweepSite.allowed in C|-*;eapply eq_rect;[exact C|];apply ArithmeticRankedOccurrenceInduction.test_ext;intros [|[|[|[|[|[|[|[|i]]]]]]]];try reflexivity;change (p i=fixed e i);symmetry;apply fixed_slot.
 -
 change (derives G (live A (fixed e) len n t g));rewrite (ArithmeticUniformHistoryStamp.live_ext A (fixed e) p len n t g (fixed_slot p q n H len u g));exact T.
Qed.
End ArithmeticUniformHistory.
Print Assumptions ArithmeticUniformHistory.descend.
