(** Bounded comprehension into a literal formed domain and its paired
    Children proof list. Each admitted token gets exactly one checked proof. *)
From Stdlib Require Import List Lia.
From ObserverExpansion Require Export BankBounds.
From PTSrk.SelfConsistency Require Import ArithmeticDiscreteOrder ArithmeticOrderDeductions ArithmeticPrefixRules ArithmeticInductionSyntax ArithmeticStrongInduction
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticDomainDeductions ArithmeticClauseFormula ArithmeticFormulaActions.
From PTSrk.FiniteObservations Require Import ArgumentSelection.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation sh := shift_term.
Local Abbreviation empty := (atom GEmpty).
Definition witness z q := BEx (bound z) (obs (act S z)(sh q)(Var 0)).
Definition wanted z q := And (token z q) (witness z q).
Lemma wanted_ren z q f:rename_formula f(wanted z q)=wanted (act f z)(rn f q).
Proof. unfold wanted,witness,token,obs,observes,BEx;cbn [rename_formula];rewrite !fact_rename;cbn [map rename_term];unfold act;rewrite !ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Ltac field n h := lazymatch n with 0=>exact(and_left _ _ _ h)|S ?k=>let q:=constr:(and_right _ _ _ h) in field k q end.
Ltac call_fits := cbn [fits];repeat split;first[assumption|apply raw_fit;assumption|exact tt].
Lemma start G z (setup:derives G(valid z)):derives G(bank z Zero).
Proof.
 pose proof (constant G (bound z) Zero GEmpty) as small.
 pose proof (fits_limit _ _ _ _ (zero _ _) small) as cap.
 eapply (save _ _ _ empty empty cap cap);unfold BankSyntax.point.
 apply and_intro;[exact small|apply and_intro;[exact small|]].
 apply and_intro;[eapply Rows.nil_domain;[field 0 setup|field 1 setup|exact tt]|].
 apply and_intro;[eapply Rows.nil_args;[field 0 setup|field 1 setup|]|apply ArithmeticStrongInduction.past_zero].
 cbn [fits];repeat split;first[apply raw_fit;first[field 2 setup|field 3 setup|exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ setup))))]|exact tt].
Qed.
Lemma previous G z n xs q (kept:derives G(cover z n xs))(sm:derives G(Le(Succ q)n))
 (ask:derives G(wanted z q)):derives G(mem z xs q).
Proof. eapply imp_elim;[eapply imp_elim;[exact(get _ _ _ _ _ kept sm)|exact(and_left _ _ _ ask)]|exact(and_right _ _ _ ask)]. Qed.
Lemma extend_cover G z n xs (setup:derives G(valid z))(old:derives G(cover z n xs))
 (nn:derives G(Le n(bound z)))(sx:derives G(Le xs(BankSyntax.limit(bound z)))):
 derives G(cover z (Succ n)(pair_term n xs)).
Proof.
 apply add_entry.
 - unfold cover,ArithmeticInductionSyntax.before;apply all_intro,imp_intro,imp_intro,imp_intro,imp_intro.
   match goal with |-derives (?A::?B::?C::?D::?J) _=>pose (move:=under_binder G D) end.
   pose proof (move _ old) as cov;rewrite cover_ren in cov.
   pose proof (move _ setup) as ready;rewrite valid_ren in ready.
   pose proof (move _ nn) as b. pose proof (move _ sx) as cap.
   lazymatch goal with |-derives ?J _=>change (derives J (mem (act S z) (pair_term(sh n)(sh xs)) (Var 0))) end.
   eapply Rows.tail_member;[do 3 apply under;field 0 ready|do 3 apply under;field 1 ready| |].
   + cbn [fits];split;[do 3 apply under;apply raw_fit;exact b|split;[do 3 apply under;exact cap|split;[|exact tt]]].
     apply raw_fit;eapply transitive;[do 3 apply under;apply here|do 3 apply under;exact b].
   + eapply previous;[do 3 apply under;exact cov|do 2 apply under;apply here|apply and_intro;[apply under,here|apply here]].
 - apply imp_intro,imp_intro. eapply Rows.head_member;[do 2 apply under;field 0 setup|do 2 apply under;field 1 setup|].
   cbn [fits];repeat split;first[do 2 apply under;apply raw_fit;exact nn|do 2 apply under;exact sx|exact tt].
Qed.
Lemma skip G z i xs ds (p:derives G(BankSyntax.point z i xs ds))(miss:derives G(Not (wanted z i)))
 (ix:derives G(Le i(bound z))):derives G(bank z (Succ i)).
Proof.
 assert(inc:derives G(Le i(Succ i))) by apply successor_right,reflexive.
 pose(x:=lift _ _ _ _ _ inc (and_left _ _ _ p)).
 pose(y:=lift _ _ _ _ _ inc (and_left _ _ _ (and_right _ _ _ p))).
 eapply (save _ _ _ xs ds (fits_limit _ _ _ _ (successor_monotone _ _ _ ix) x) (fits_limit _ _ _ _ (successor_monotone _ _ _ ix) y)).
 unfold BankSyntax.point;apply and_intro;[exact x|apply and_intro;[exact y|apply and_intro;[field 2 p|apply and_intro;[field 3 p|]]]].
 apply add_entry;[exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ p))))|].
 apply imp_intro,imp_intro,false_elim. eapply imp_elim;[do 2 apply under;exact miss|apply and_intro;[apply under,here|apply here]].
Qed.
Lemma put G z i xs ds d (setup:derives G(valid z))(ix:derives G(Le i(bound z)))
 (p:derives G(BankSyntax.point z i xs ds)) (ty:derives G(token z i)) (bd:derives G(Le d(bound z))) (o:derives G(obs z i d)):
 derives G(bank z (Succ i)).
Proof.
 pose (bx:=and_left _ _ _ p). pose (by0:=and_left _ _ _ (and_right _ _ _ p)).
 pose (cx:=fits_limit _ _ _ _ (successor_right _ _ _ ix) bx).
 pose (cy:=fits_limit _ _ _ _ (successor_right _ _ _ ix) by0).
 pose (nx:=pair_step _ _ _ _ _ (small_input _ _ _ _ ix) bx).
 pose (ny:=pair_step _ _ _ _ _ (small_input _ _ _ _ bd) by0).
 pose (last:=successor_monotone _ _ _ ix).
 pose (qa:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ setup))).
 pose (en:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ setup)))).
 pose (arg:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ setup)))).
 eapply (save _ _ _ _ _ (fits_limit _ _ _ _ last nx) (fits_limit _ _ _ _ last ny)).
 unfold BankSyntax.point. apply and_intro;[exact nx|apply and_intro;[exact ny|apply and_intro]].
 - eapply Rows.cons_domain;[field 0 setup|field 1 setup|call_fits|exact ty|field 2 p].
 - apply and_intro;[eapply Rows.cons_args;[field 0 setup|field 1 setup|call_fits|exact o|field 3 p]|].
   apply extend_cover;[exact setup|exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ p))))|exact ix|exact cx].
Qed.
Lemma advance G z i (setup:derives G(valid z)) (ix:derives G(Le i(bound z))) (old:derives G(bank z i)):
 derives G(bank z (Succ i)).
Proof.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact old].
 unfold ArithmeticQuantifierBlocks.raise;rewrite bank_ren.
 match goal with |-derives (?H::?J) _=>pose (mv:=under_block 2 G (BankSyntax.limit(bound z)) H);pose (oldpoint:=here J H) end.
 pose proof (mv _ setup) as data;rewrite valid_ren in data. pose proof (mv _ ix) as fit.
 pose(z':=act (fun x=>2+x) z). pose(i':=rn(fun x=>2+x)i).
 eapply or_elim;[apply (classical _ (wanted z' i'))| |].
 - eapply ex_elim;[eapply and_right;apply here|].
   unfold shift_formula;rewrite bank_ren.
   match goal with |-derives (?H::map _ ?C) _=>pose (mw:=under_binder C H);pose (num:=and_left _ _ _ (here (map shift_formula C) H));pose (row0:=and_right _ _ _ (here (map shift_formula C) H)) end.
   pose proof (mw _ (under _ _ _ data)) as setup1;rewrite valid_ren in setup1.
   pose proof (mw _ (under _ _ _ oldpoint)) as orig;rewrite point_ren in orig.
   pose proof (mw _ (under _ _ _ fit)) as inc.
   eapply (put _ (act S z') (sh i') _ _ (Var 0));[exact setup1|exact inc|exact orig| |exact num|exact row0].
   match goal with |-derives (_::map _ (?A::?C)) _=>pose proof (mw _ (and_left _ _ _ (here C A))) as hh end.
   unfold token in *;rewrite fact_rename in hh;exact hh.
 - eapply skip;[apply under;exact oldpoint|apply here|apply under;exact fit].
Qed.
Lemma bank_ext z v n (eqv:forall i,z i=v i):bank z n=bank v n.
Proof. unfold bank,BankSyntax.point,cover,entry,token,obs,observes,mem,dom,args,bound,act;repeat rewrite eqv;reflexivity. Qed.
Definition stage z i:=Imp(Le i(Succ(bound z)))(bank z i).
Definition property z:=stage (act S z)(Var 0).
Lemma inst_stage z i:inst i(property z)=stage z i.
Proof. unfold inst,property,stage;cbn [subst_formula];rewrite bank_sub;f_equal;[cbn [subst_term];f_equal;f_equal;apply instantiate_shift_term|].
 apply bank_ext;intro x;apply instantiate_shift_term. Qed.
Lemma next_stage z:subst_formula next_subst(property z)=stage (act S z)(Succ(Var 0)).
Proof. unfold property,stage;cbn [subst_formula];rewrite bank_sub.
 assert (same:forall t,subst_term next_subst(sh t)=sh t) by (intro t;apply ArithmeticOrderDeductions.next_shift).
 f_equal;[cbn [subst_term];f_equal;f_equal;apply same|apply bank_ext;intro x;apply same]. Qed.
Theorem construct G z (setup:derives G(valid z)):derives G(bank z (Succ(bound z))).
Proof.
 assert (scan:derives G(All(property z))).
 { apply induct.
   - apply bounded_imp;[apply bounded_le|apply closed_bank].
   - rewrite inst_stage;apply imp_intro,start,under,setup.
   - pose proof (renaming _ _ S setup) as ready;rewrite valid_ren in ready.
     apply all_intro,imp_intro;rewrite next_stage;apply imp_intro.
     eapply advance;[do 2 apply under;exact ready|apply ArithmeticDiscreteOrder.reflects,here|].
     eapply imp_elim;[apply under,here|eapply ArithmeticCallBounds.ArithmeticCallBounds.forget_successor;apply here]. }
 pose proof(all_elim _ _ (Succ(bound z)) scan) as res;rewrite inst_stage in res.
 exact(imp_elim _ _ _ res (reflexive _ _)).
Qed.
Definition sentence:=Nat.iter 8 All (Imp(valid Var)(bank Var (Succ(bound Var)))).
Theorem universal:derives [] sentence.
Proof. unfold sentence;cbn [Nat.iter];do 8 apply all_intro;apply imp_intro,construct,here. Qed.
Print Assumptions universal.
