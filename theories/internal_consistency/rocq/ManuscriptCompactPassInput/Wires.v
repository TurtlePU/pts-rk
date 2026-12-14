(** Both literal pass outputs at the entering digit. The two auxiliary
    measurement tables and the common replay history are allocated in EA. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticSourceModelWitnesses ArithmeticOrderDeductions ArithmeticTermNodesProgram ArithmeticWorkerBodySortSupport
 ArithmeticExponentLaws ArithmeticQuantifierBlocks.
From ManuscriptArithmeticPass Require Import DegreeProgram RawViews.
From ManuscriptCompactPassInput Require Import Recover Measured ScopePrice.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation env:=(nat->term).
Lemma counted G tag a N (I:derives G(active tag a))(C:derives G(ArithmeticTermNodesProgram.model(node_width a)N)):
 derives G(bill tag a).
Proof.
 eapply ex_elim;[exact(ArithmeticWorkerBodySortSupport.exists_model G(sort_width tag a))|].
 match goal with |-derives (?M::?J) _=>pose(mv:=ArithmeticSourceModelWitnesses.under_binder G M);pose(h:=here J M)end.
 unfold shift_formula;rewrite bill_ren.
 pose proof(mv _ I)as i;rewrite active_ren in i.
 pose proof(mv _ C)as c;rewrite ArithmeticTermNodesProgram.model_rename,node_width_ren in c.
 pose(s:=and_right _ _ _ h).
 apply(Measured.priced _ _ _ (shift_term N)(Var 0) i c).
 unfold shift_term;rewrite <-sort_width_ren;exact s.
Qed.
Lemma on_scopes G tag a (I:derives G(active tag a)):derives G(bill tag a).
Proof.
 eapply ex_elim;[exact(ArithmeticTermNodesProgram.exists_model G(node_width a))|].
 match goal with |-derives (?M::?J) _=>pose(mv:=ArithmeticSourceModelWitnesses.under_binder G M);pose(h:=here J M)end.
 unfold shift_formula;rewrite bill_ren.
 pose proof(mv _ I)as i;rewrite active_ren in i.
 apply(counted _ _ _ (Var 0)i);unfold shift_term;rewrite <-node_width_ren;exact(and_right _ _ _ h).
Qed.
Definition fields z T V H W R d n s h x y c (i:nat):=nth i[z;T;V;H;W;R;d;n;s;h;x;y;c]Zero.
Local Ltac part h:=first [exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h) in part r].
Theorem both G a (P:derives G(Recover.input a)):derives G(estimates Q(a 0)(a 10)(a 11)).
Proof.
 eapply(Recover.from_row Q ltac:(reflexivity));[|exact P].
 intros J e V H W R x y c i rows.
 pose(E:=fields(e 0)(e 1)V H W R(e 6)(e 7)(e 8)(e 9)x y c).
 assert(active_row:forall tag,derives J(active tag E)).
 { intro tag;apply and_intro;[part i|apply and_intro;[destruct tag;part i|]].
   apply and_intro;[part rows|apply and_intro;[part rows|apply and_intro;[part rows|destruct tag;part rows]]]. }
 exact(and_intro _ _ _ (on_scopes J true E(active_row true))(on_scopes J false E(active_row false))).
Qed.
Theorem from_row G z T V H W R d n s h x y c (old:derives G(RawViews.old z T))
 (subject:derives G(sc z T n s))(marks:derives G(sc z T n h))(passes:derives G(table V W R H))
 (service:derives G(RawViews.old W R))(row:derives G(pass V H d s h x y c)):
 derives G(And(Le x(Q z))(Le y(Q z))).
Proof.
 apply(both G(fields z T V H W R d n s h x y c)).
 repeat first[assumption|apply and_intro].
Qed.
Definition sentence:=ArithmeticQuantifierBlocks.alls 13(Imp(Recover.input Var)(estimates Q(Var 0)(Var 10)(Var 11))).
Theorem universal:derives [] sentence.
Proof. do 13 apply all_intro;apply imp_intro;apply(both _ Var),here. Qed.
Print Assumptions from_row.
Print Assumptions universal.
