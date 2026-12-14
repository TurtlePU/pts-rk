(** The two erased sort sites are chosen independently inside the fixed
    site tables. Only the original Scope rows are passed to the caller. *)
From Stdlib Require Import List Lia.
From ManuscriptSourceStageTyping Require StageSorts.
From ManuscriptUntaggedEquality Require Sites StagePacket Midpoint.
From ManuscriptArithmeticTyping Require TypingProgram.
From AgreementIntegration Require AgreementProjectedRows.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From PTSrk.SelfConsistency Require Import ArithmeticArgumentPruning.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Local Abbreviation U:=TypingProgram.sort.
Definition matrix:=Sites.site(fun i=>Var(4+i))(Var 2)(Var 3)(Var 0)(Var 1).
Definition choice (e:nat->term)n x:=RoundLogic.locals 2(e 4)matrix[n;x]e.
Lemma matrix_at e n x u:RoundLogic.call matrix(RoundLogic.front 2 u++[n;x])e=Sites.site e n x(u 0)(u 1).
Proof. unfold RoundLogic.call,matrix;rewrite Sites.site_sub;reflexivity. Qed.
Lemma moved e n x f:rename_formula f(choice e n x)=choice(act f e)(rn f n)(rn f x).
Proof. unfold choice;rewrite RoundLogic.locals_ren;reflexivity. Qed.
Lemma put G e n x v a (row:derives G(Sites.site e n x v a)):derives G(choice e n x).
Proof.
 pose(u:=fun i=>nth i[v;a]Zero). pose(er:=and_left _ _ _(and_right _ _ _ row)).
 eapply(RoundLogic.introduce _ _ _ _ _ _ u);[intros [|[|i]] b;try lia;
 first[exact(Payment.within _ _ _ _ _ 1 er)|exact(Payment.within _ _ _ _ _ 2 er)]|rewrite matrix_at;exact row].
Qed.
Lemma take G e n x Z (ready:derives G(choice e n x))
 (use:forall J f v a,mv G J f->derives J(Sites.site(act f e)(rn f n)(rn f x)v a)->derives J(rename_formula f Z)):
 derives G Z.
Proof. eapply RoundLogic.eliminate;[exact ready|];intros J f m u _ row;cbn[map]in row;rewrite matrix_at in row.
 exact(use J f (u 0)(u 1)m row). Qed.
Lemma choose G Q O tag W R S H n x (e:=Midpoint.sites Q tag W R S H)
 (old:derives G(model Q O(Succ Q)))(tables:derives G(Sites.tables e))
 (rw:derives G(Le(Midpoint.fee Q)W))(sw:derives G(Le(Midpoint.fee Q)S))
 (scope:derives G(fact O(Succ Q)Scope[n;x])):derives G(choice e n x).
Proof. eapply Midpoint.choose;[exact old|exact tables|exact rw|exact sw|exact scope|].
 intros J f v a m row;rewrite moved;exact(put _ _ _ _ _ _ row). Qed.
Local Ltac move_sort lemma m h name:=pose proof(m _ h)as name;rewrite lemma in name;
 unfold U in name;rewrite !ArithmeticArgumentPruning.unary_rename in name.
Lemma chosen_left G e p z n k l v a (tables:derives G(Sites.tables e))(fund:AgreementProjectedRows.supply G p)
 (raw_room:derives G(Le z(p 2)))(six_room:derives G(Le z(p 0)))
 (site_raw:derives G(Le(e 2)(p 2)))(site_six:derives G(Le(e 4)(p 0)))
 (packet:derives G(StagePacket.packet e z n(U k)(U l)))
 (left:derives G(Sites.site e n(U k)v a))(right:derives G(choice e n(U l))):derives G(Eq k l).
Proof.
 eapply take;[exact right|]. intros J f w b m row.
 pose proof(m _ tables)as T;rewrite Sites.tables_ren in T.
 move_sort StagePacket.packet_ren m packet E. move_sort Sites.site_ren m left L.
 unfold U in row;rewrite ArithmeticArgumentPruning.unary_rename in row.
 exact(StageSorts.at_sites J _ _ _ _ _ _ _ _ _ _ T(AgreementProjectedRows.move G J f p m fund)
   (m _ raw_room)(m _ six_room)(m _ site_raw)(m _ site_six)E L row).
Qed.
Theorem from_choices G e p z n k l (tables:derives G(Sites.tables e))
 (fund:AgreementProjectedRows.supply G p)
 (raw_room:derives G(Le z(p 2)))(six_room:derives G(Le z(p 0)))
 (site_raw:derives G(Le(e 2)(p 2)))(site_six:derives G(Le(e 4)(p 0)))
 (packet:derives G(StagePacket.packet e z n(U k)(U l)))
 (L:derives G(choice e n(U k)))(R':derives G(choice e n(U l))):derives G(Eq k l).
Proof.
 eapply take;[exact L|]. intros J f v a m row.
 pose proof(m _ tables)as T;rewrite Sites.tables_ren in T. move_sort StagePacket.packet_ren m packet E.
 move_sort moved m R' V. unfold U in row;rewrite ArithmeticArgumentPruning.unary_rename in row.
 exact(chosen_left J _ _ _ _ _ _ _ _ T(AgreementProjectedRows.move G J f p m fund)
  (m _ raw_room)(m _ six_room)(m _ site_raw)(m _ site_six)E row V).
Qed.
Theorem from_scopes G Q O tag W R S H p z n k l (e:=Midpoint.sites Q tag W R S H)
 (old:derives G(model Q O(Succ Q)))(tables:derives G(Sites.tables e))
 (rw:derives G(Le(Midpoint.fee Q)W))(sw:derives G(Le(Midpoint.fee Q)S))
 (fund:AgreementProjectedRows.supply G p)
 (raw_room:derives G(Le z(p 2)))(six_room:derives G(Le z(p 0)))
 (site_raw:derives G(Le W(p 2)))(site_six:derives G(Le S(p 0)))
 (packet:derives G(StagePacket.packet e z n(U k)(U l)))
 (left:derives G(fact O(Succ Q)Scope[n;U k]))(right:derives G(fact O(Succ Q)Scope[n;U l])):
 derives G(Eq k l).
Proof.
 pose(L:=choose _ _ _ _ _ _ _ _ _ _ old tables rw sw left).
 pose(R':=choose _ _ _ _ _ _ _ _ _ _ old tables rw sw right).
 exact(from_choices _ _ _ _ _ _ _ tables fund raw_room six_room site_raw site_six packet L R').
Qed.
Print Assumptions from_scopes.
