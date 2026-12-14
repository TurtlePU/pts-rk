(** Construct both observers for the binder lift from existing independent
    source-scope and shift facts. The target stamp is the original number. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticDomainSyntax ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticOriginalModelExistence ArithmeticModelCarrier ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticShiftEnvelopes ArithmeticShiftOutputScope ArithmeticSourceModelWitnesses ArithmeticRankedRedexProgram ArithmeticRankStampShiftSyntax ArithmeticRankStampShift.
Module ArithmeticRankStampShiftSupply.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation raw:=ArithmeticCheckerFacts.model.
Local Abbreviation fact:=ArithmeticCheckerFacts.fact.
Local Abbreviation ranked:=ArithmeticRankedRedexProgram.model.
Local Abbreviation mark:=ArithmeticRankedRedexProgram.fact.
Local Abbreviation cap:=ArithmeticRankStampShiftSyntax.capacity.
Definition size V W:=cap (Succ (Add V W)).
Definition slots V S E m W R Z i:=match i with 0=>V|1=>S|2=>R|3=>W|4=>size V W|5=>Z|6=>E|_=>m end.
Theorem supplied G V S E m W R Z d n t l g h j u (SM:derives G (ranked V E m S)) (O:derives G (mark S V d n t l g h))
 (RM:derives G (raw W R (Succ W))) (ZM:derives G (ranked (size V W) R (Succ W) Z))
 (SH:derives G (fact R (Succ W) Shift [j;t;u])) (SC:derives G (fact R (Succ W) Scope [Succ n;u])):
 derives G (mark Z (size V W) d (Succ n) u l g h).
Proof. eapply (ArithmeticRankStampShift.shift G (slots V S E m W R Z));[repeat split;first [exact SM|exact ZM|exact RM|apply reflexive]|exact O|exact SH|exact SC]. Qed.
Lemma size_rename V W f:rename_term f (size V W)=size (rename_term f V) (rename_term f W).
Proof. unfold size,cap,ArithmeticRankedRedexProgram.query;rewrite ArithmeticCallSyntax.invoke_rename;reflexivity. Qed.
Theorem target G V S E m W R d n t l g h j u X (SM:derives G (ranked V E m S)) (O:derives G (mark S V d n t l g h))
 (RM:derives G (raw W R (Succ W))) (SH:derives G (fact R (Succ W) Shift [j;t;u])) (SC:derives G (fact R (Succ W) Scope [Succ n;u]))
 (use:forall K f Z,ext G K f->derives K (ranked (rename_term f (size V W)) (rename_term f R) (Succ (rename_term f W)) Z)->
 derives K (mark Z (rename_term f (size V W)) (rename_term f d) (Succ (rename_term f n)) (rename_term f u) (rename_term f l) (rename_term f g) (rename_term f h))->derives K (rename_formula f X)):derives G X.
Proof.
 eapply ex_elim;[exact (ArithmeticRankedRedexProgram.exists_model G (size V W) R (Succ W))|].
 match goal with |-derives (?C::?J) _=>pose (m1:=ArithmeticSourceModelWitnesses.under_binder G C);pose proof (and_right _ _ _ (here J C)) as Z end.
 eapply (use _ Datatypes.S (Var 0));[exact m1|exact Z|];rewrite size_rename.
 pose proof (m1 _ SM) as sm;rewrite ArithmeticRankedRedexProgram.model_rename in sm;pose proof (m1 _ O) as o;rewrite ArithmeticRankedRedexProgram.fact_rename in o;pose proof (m1 _ RM) as rm;rewrite ArithmeticCheckerFacts.model_rename in rm;pose proof (m1 _ SH) as sh;rewrite ArithmeticCheckerFacts.fact_rename in sh;pose proof (m1 _ SC) as sc;rewrite ArithmeticCheckerFacts.fact_rename in sc.
 eapply supplied;[exact sm|exact o|exact rm|unfold shift_term in Z;rewrite size_rename in Z;exact Z|exact sh|exact sc].
Qed.
Definition base B W:=Add (ArithmeticShiftEnvelopes.limit B) W.
Lemma base_rename B W f:rename_term f (base B W)=base (rename_term f B) (rename_term f W).
Proof. unfold base;cbn [rename_term];rewrite ArithmeticShiftEnvelopes.limit_rename;reflexivity. Qed.
Theorem fresh G V S E m B T W R d n t l g h j u X
 (SM:derives G (ranked V E m S)) (O:derives G (mark S V d n t l g h))
 (BM:derives G (raw B T (Succ B))) (RM:derives G (raw W R (Succ W)))
 (J:derives G (Le j n)) (C:derives G (fact T (Succ B) Scope [n;t])) (H:derives G (fact R (Succ W) Shift [j;t;u]))
 (use:forall K f A Q Z,ext G K f->derives K (raw A Q (Succ A))->derives K (ranked (size (rename_term f V) A) Q (Succ A) Z)->
 derives K (fact Q (Succ A) Scope [Succ (rename_term f n);rename_term f u])->
 derives K (mark Z (size (rename_term f V) A) (rename_term f d) (Succ (rename_term f n)) (rename_term f u) (rename_term f l) (rename_term f g) (rename_term f h))->derives K (rename_formula f X)):derives G X.
Proof.
 set (A:=base B W);eapply ex_elim;[exact (ArithmeticOriginalModelExistence.exists_model G A (Succ A))|].
 match goal with |-derives (?C0::?K) _=>pose (f:=Datatypes.S);pose (m1:=ArithmeticSourceModelWitnesses.under_binder G C0);pose proof (and_right _ _ _ (here K C0)) as big end.
 pose proof (m1 _ SM) as sm;rewrite ArithmeticRankedRedexProgram.model_rename in sm;pose proof (m1 _ O) as o;rewrite ArithmeticRankedRedexProgram.fact_rename in o;pose proof (m1 _ BM) as bm;rewrite ArithmeticCheckerFacts.model_rename in bm;pose proof (m1 _ RM) as rm;rewrite ArithmeticCheckerFacts.model_rename in rm;pose proof (m1 _ C) as cs;rewrite ArithmeticCheckerFacts.fact_rename in cs;pose proof (m1 _ H) as ch;rewrite ArithmeticCheckerFacts.fact_rename in ch.
 match goal with |-derives ?K _=>assert (hu:derives K (fact (Var 0) (Succ(shift_term A)) Shift [shift_term j;shift_term t;shift_term u])) end.
 { eapply ArithmeticModelCarrier.original_fact;[unfold shift_term,A;rewrite base_rename;apply ArithmeticDigitBounds.extend_left|exact rm|exact big|exact ch]. }
 pose proof (ArithmeticShiftOutputScope.output_scope _ (shift_term B) (shift_term T) (shift_term A) (Var 0) (shift_term n) (shift_term j) (shift_term t) (shift_term u) bm big
  ltac:(unfold shift_term,A;rewrite base_rename;apply ArithmeticAdditionCancellation.extend_right) (m1 _ J) cs hu) as shifted.
 apply (target _ (shift_term V) (shift_term S) (shift_term E) (shift_term m) (shift_term A) (Var 0) (shift_term d) (shift_term n) (shift_term t) (shift_term l) (shift_term g) (shift_term h) (shift_term j) (shift_term u));try assumption.
 intros K g0 Z m2 z obs;set (r:=fun i=>g0 (f i));assert (mm:ext G K r) by (intros F P;unfold r;rewrite <-ArithmeticDomainSyntax.rename_formula_comp;exact (m2 _ (m1 _ P))).
 unfold shift_formula;rewrite ArithmeticDomainSyntax.rename_formula_comp;eapply (use K r (rename_term g0 (shift_term A)) (rename_term g0 (Var 0)) Z mm).
 - pose proof (m2 _ big) as b;rewrite ArithmeticCheckerFacts.model_rename in b;exact b.
 - rewrite size_rename in z;unfold shift_term in z;rewrite ArithmeticEquality.rename_term_comp in z;exact z.
 - pose proof (m2 _ shifted) as c;rewrite ArithmeticCheckerFacts.fact_rename in c;cbn [map rename_term] in c;unfold shift_term in c;rewrite !ArithmeticEquality.rename_term_comp in c;unfold shift_term;rewrite ArithmeticEquality.rename_term_comp;exact c.
 - rewrite size_rename in obs;unfold shift_term in obs;rewrite !ArithmeticEquality.rename_term_comp in obs;unfold shift_term;rewrite ArithmeticEquality.rename_term_comp;exact obs.
Qed.
End ArithmeticRankStampShiftSupply.
Print Assumptions ArithmeticRankStampShiftSupply.fresh.
