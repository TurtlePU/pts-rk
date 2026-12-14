(** A single supplied ordinary tower funds the complete arithmetic pass.
    Its sampled ledger has a bounded witness built by finite collection. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSourceModelWitnesses ArithmeticBoundedQuantifierBlocks
 ArithmeticClauseAssignments ArithmeticClauseFormula ArithmeticAdditionOrder ArithmeticAdditionCancellation
 ArithmeticAdditionAssociativity ArithmeticCallSyntax ArithmeticMultiplicationOrder ArithmeticProductComparison
 ArithmeticExponentLaws ArithmeticDiscreteOrder ArithmeticSuccessorDeductions ArithmeticCallBounds
 ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticTowerSyntax ArithmeticWorkerBodyEnvironment
 ArithmeticSourceWindowBudget ArithmeticTowerFixedIteration ArithmeticTermTowerBounds ArithmeticFiniteSetActions
 ArithmeticTreeCodes ArithmeticDomainDeductions ArithmeticQuantifierBlocks ArithmeticFiniteChoiceSyntax.
From ManuscriptArithmeticPass Require Import Workspace PassFunding PassInduction TowerSampling.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation digit:=ArithmeticBoundedDigits.digitF.
Local Abbreviation cap:=ArithmeticFiniteSetActions.capacity.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Definition stride:=354.
Lemma stride_exact:ArithmeticTermTowerBounds.height(Workspace.next(Var 0))=stride.
Proof. vm_compute;reflexivity. Qed.
Lemma next_bound G x:derives G(Le(Workspace.next x)(ArithmeticTermTowerBounds.iterate stride x)).
Proof.
 pose proof(ArithmeticTermTowerBounds.expression_bound (Workspace.next(Var 0)) G (fun _=>x)x(fun _=>reflexive G x))as P.
 rewrite Workspace.next_sub,stride_exact in P;exact P.
Qed.
Lemma block G z i:derives G(Le(ArithmeticTowerFixedIteration.advance stride(index stride z i))(index stride z (Succ i))).
Proof.
 eapply left_equality with(s:=Add(index stride z i)(ArithmeticTreeCodes.numeral stride));
 [apply symmetry,ArithmeticTowerFixedIteration.advance_add|].
 eapply left_equality;[apply symmetry,ArithmeticAdditionAssociativity.associative|].
 eapply right_equality;[apply addition_right,symmetry,arithmetic,multiplication_successor|apply reflexive].
Qed.
Definition with_ledger p z L:=setup(width p)(history p)(service p)(raw p)(seed p)(source p)(degree p)(ceiling p)L(Succ(maximum z))(height p).
Definition room p z a:=And(valid z) (And(digit(physical z)(radix z)(base z)a)
 (And(Le(seed p)a) (And(Le(index stride z (height p))(top z))
 (And(Le(maximum z)(ceiling p)) (And(Le(cap(Succ(maximum z)))(ceiling p))
 (And(Le(price(maximum z))(width p)) (Le(maximum z)(service p)))))))).
Lemma room_ren p z a f:rename_formula f(room p z a)=room(act(rn f)p)(map_window(rn f)z)(rn f a).
Proof. unfold room,price;cbn [rename_formula];rewrite valid_ren,ArithmeticBoundedDigitSubstitution.bounded_digit_rename,
 index_ren,ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.
Local Ltac pick h:=first [exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in pick r].
Lemma prepare G p z start L i a b (F:derives G(room p z start))(I:derives G(Le(Succ i)(height p)))
 (B:derives G(Le b(maximum z)))(A:derives G(Le a(maximum z)))(old_digit:derives G(digit L(Succ(maximum z))i b))
 (old_value:derives G(selected stride z i b))(new_value:derives G(selected stride z (Succ i)a)):
 derives G(funds(with_ledger p z L)i a).
Proof.
 assert(sg:derives G(valid z))by pick F.
 assert(last:derives G(Le(index stride z (height p))(top z)))by pick F.
 pose (bound:=transitive _ _ _ _ (index_mono stride _ z _ _ I) last).
 assert(prev:derives G(Le(index stride z i)(top z)))by
 (eapply transitive;[apply index_mono,successor_right,reflexive|exact bound]).
 apply (pay_layer G (with_ledger p z L)i a b old_digit).
 - eapply transitive with(t:=start);[pick F|].
   eapply ArithmeticWorkerBodyEnvironment.digit_order;[exact sg|apply ArithmeticAdditionCancellation.extend_right|exact prev|pick F|exact old_value].
 - eapply transitive;[apply next_bound|].
   exact(ArithmeticSourceWindowBudget.repeated stride _ _ _ _ _ _ _ _ _ sg (block _ _ _) bound old_value new_value).
 - eapply transitive;[exact A|pick F].
 - eapply transitive with(t:=cap(Succ(maximum z)));[|pick F]. unfold cap;apply ArithmeticExponentLaws.monotone,ArithmeticProductComparison.monotone;
   [apply reflexive|apply ArithmeticSuccessorDeductions.successor_monotone,B].
 - eapply transitive;[apply ArithmeticTermTowerBounds.monotone,A|pick F].
 - eapply transitive;[exact A|pick F].
Qed.
Lemma fund_row G p z start L i a (F:derives G(room p z start))(R:derives G(samples stride z L(height p)))
 (I:derives G(Le(Succ i)(height p)))(D:derives G(digit L(Succ(maximum z))(Succ i)a)):
 derives G(funds(with_ledger p z L)i a).
Proof.
 pose(pair:=at_sample stride _ _ _ _ _ _ R I D).
 eapply(with_sample stride _ _ _ _ i _ R (ArithmeticCallBounds.forget_successor _ _ _ I)).
 intros J f m b B old_digit old_value;rewrite funds_ren.
 pose proof(m _ F)as frame;rewrite room_ren in frame.
 pose proof(m _ (and_left _ _ _ pair))as new_value;rewrite selected_ren in new_value.
 exact(prepare J (act(rn f)p)(map_window(rn f)z)(rn f start)(rn f L)(rn f i)(rn f a)b frame (m _ I) B
   (m _ (and_right _ _ _ pair)) old_digit old_value new_value).
Qed.
Theorem schedule_from_samples G p z start L (F:derives G(room p z start))(R:derives G(samples stride z L(height p))):
 derives G(schedule(with_ledger p z L)).
Proof.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro.
 pose proof(ArithmeticBoundedQuantifierBlocks.push 2 (ceiling p) G _ F)as f;unfold ArithmeticQuantifierBlocks.raise in f;rewrite room_ren in f.
 pose proof(ArithmeticBoundedQuantifierBlocks.push 2 (ceiling p) G _ R)as r;unfold ArithmeticQuantifierBlocks.raise in r;rewrite samples_ren in r.
 eapply (fund_row _ (act(ArithmeticClauseFormula.up 2)p)(map_window(ArithmeticClauseFormula.up 2)z)
   (ArithmeticClauseFormula.up 2 start)(ArithmeticClauseFormula.up 2 L)(Var 1)(Var 0));
 [do 2 apply under;exact f|do 2 apply under;exact r|apply under,here|apply here].
Qed.
Definition grant p z:=BEx(limit z (height p))
 (And(samples stride (map_window shift_term z)(Var 0)(shift_term(height p)))
 (schedule(with_ledger(act shift_term p)(map_window shift_term z)(Var 0)))).
Theorem construct G p z start (F:derives G(room p z start)):derives G(grant p z).
Proof.
 pose proof(collect stride G z (height p) ltac:(pick F) ltac:(pick F))as C.
 eapply ex_elim;[exact C|].
 apply (ArithmeticDomainDeductions.fresh_exists),and_intro;[eapply and_left,here|].
 match goal with |-derives ?J _=>assert(R:derives J (samples stride (map_window shift_term z)(Var 0)(shift_term(height p)))) end.
 { unfold shift_term,samples;rewrite <-rel_ren;eapply and_right,and_right,here. }
 apply and_intro;[exact R|].
 pose proof(renaming _ _ S F)as f;rewrite room_ren in f.
 eapply schedule_from_samples;[apply under;exact f|exact R].
Qed.
