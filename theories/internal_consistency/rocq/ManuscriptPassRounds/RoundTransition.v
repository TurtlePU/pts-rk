(** Open one fixed pass inside a common digit budget. All five witnesses are
    the actual service, history, two outputs and count. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticOrderDeductions ArithmeticSourceModelWitnesses
 ArithmeticFiniteSetActions ArithmeticExponentLaws ArithmeticProductComparison ArithmeticSuccessorDeductions.
From ManuscriptArithmeticPass Require Import DegreeProgram RawViews PassRows Workspace Packets.
From ManuscriptFixedPass Require Import Resources Allocation Endpoint.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptPassRounds Require RoundBudget.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation sh:=shift_term.
Local Opaque service store old table.
Definition actual w n d s h R H x y c:=And(installed w R H)(And(pass(store w)H d s h x y c)
 (And(sc(service w)R n x)(And(sc(service w)R n y)(Le c(service w))))).
Definition code:=actual (Var 5)(Var 6)(Var 7)(Var 8)(Var 9)(Var 0)(Var 1)(Var 2)(Var 3)(Var 4).
Lemma actual_sub w n d s h R H x y c f:subst_formula f(actual w n d s h R H x y c)=
 actual(st f w)(st f n)(st f d)(st f s)(st f h)(st f R)(st f H)(st f x)(st f y)(st f c).
Proof. unfold actual,installed,pass,sc;cbn [subst_formula];rewrite old_sub,table_sub,!fact_subst;
 cbn [subst_term];rewrite (store_sub w f),(service_sub w f);reflexivity. Qed.
Lemma actual_ren w n d s h R H x y c f:rename_formula f(actual w n d s h R H x y c)=
 actual(rn f w)(rn f n)(rn f d)(rn f s)(rn f h)(rn f R)(rn f H)(rn f x)(rn f y)(rn f c).
Proof. unfold actual,pass,sc;cbn [rename_formula];rewrite installed_ren,!fact_rename;
 cbn [rename_term];rewrite (store_ren w f),(service_ren w f);reflexivity. Qed.
Definition funded M w n d s h:=locals 5 M code [w;n;d;s;h] (fun _=>Zero).
Lemma funded_ren M w n d s h f:rename_formula f(funded M w n d s h)=funded(rn f M)(rn f w)(rn f n)(rn f d)(rn f s)(rn f h).
Proof. unfold funded;rewrite locals_ren;reflexivity. Qed.
Lemma write G M w n d s h R H x y c (W:derives G(Le(service w)M))(br:derives G(Le R M))(bh:derives G(Le H M))
 (D:derives G(installed w R H))(P:derives G(pass(store w)H d s h x y c))(X:derives G(sc(service w)R n x))
 (Y:derives G(sc(service w)R n y))(C:derives G(Le c(service w))):derives G(funded M w n d s h).
Proof. apply(introduce G 5 M code [w;n;d;s;h] (fun _=>Zero) (fields[R;H;x;y;c]Var)).
 - intros [|[|[|[|[|j]]]]] k;try lia;[exact br|exact bh| | |eapply transitive;[exact C|exact W]].
   + exact(transitive _ _ _ _ (field _ _ _ _ _ 1 X) W).
   + exact(transitive _ _ _ _ (field _ _ _ _ _ 1 Y) W).
 - change (derives G(subst_formula (fields [R;H;x;y;c;w;n;d;s;h](fun _=>Zero)) code));unfold code;rewrite actual_sub. apply and_intro;[exact D|apply and_intro;[exact P|apply and_intro;[exact X|apply and_intro;assumption]]].
Qed.
Lemma with_rows G M w n d s h R H (W:derives G(Le(service w)M))(B:derives G(Le R M))(C:derives G(Le H M))
 (A:derives G(installed w R H))(out:derives G(output w R H d n s h)):derives G(funded M w n d s h).
Proof. eapply(open_packet _ _ _ _ _ _ _ _ _ out);intros J f m x y c row X Y F;rewrite funded_ren.
 pose proof(m _ W)as room;cbn [rename_formula] in room;rewrite (service_ren w f) in room.
 pose proof(m _ A)as a;rewrite (installed_ren w R H f) in a.
 rewrite (store_ren w f) in row;rewrite (service_ren w f) in X,Y,F.
 exact(write _ _ _ _ _ _ _ _ _ _ _ _ room (m _ B)(m _ C)a row X Y F).
Qed.
Lemma with_history G M w n d s h R (W:derives G(Le(service w)M))(B:derives G(Le R M))
 (C:derives G(Le(RoundBudget.table_bound(store w))M))(A:derives G(old(service w)R))
 (out:derives G(Endpoint.history w R d n s h)):derives G(funded M w n d s h).
Proof.
 eapply ex_elim;[exact out|];unfold shift_formula;rewrite funded_ren.
 match goal with |-derives (?F::?J) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G F);pose(hereF:=here J F) end.
 pose proof(m _ W)as room;cbn [rename_formula] in room;rewrite (service_ren w S) in room.
 eapply(with_rows _ _ _ _ _ _ _ (sh R)(Var 0));[exact room|exact(m _ B)| | |exact(and_right _ _ _ (and_right _ _ _ hereF))].
 - exact(transitive _ _ _ _ (and_left _ _ _ hereF)(m _ C)).
 - apply and_intro;[pose proof(m _ A)as a;rewrite (Allocation.old_ren (service w) R S),(service_ren w S) in a;exact a|].
   unfold sh;rewrite <-(store_ren w S),<-(service_ren w S);exact(and_left _ _ _ (and_right _ _ _ hereF)).
Qed.
Theorem construct G M w orig n d s h (I:derives G(input w orig d n s h))(W:derives G(Le(service w)M))
 (C:derives G(Le(RoundBudget.table_bound(store w))M)):derives G(funded M w n d s h).
Proof.
 assert(B:derives G(Le(RoundBudget.table_bound(service w))M)).
 { eapply transitive;[|exact C]. apply ArithmeticExponentLaws.monotone,ArithmeticProductComparison.monotone;[apply reflexive|apply ArithmeticSuccessorDeductions.successor_monotone,pass_room]. }
 eapply ex_elim;[exact(Endpoint.construct _ _ _ _ _ _ _ I)|];unfold shift_formula;rewrite funded_ren.
 match goal with |-derives (?F::?J) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G F);pose(hereF:=here J F) end.
 pose proof(m _ W)as room;cbn [rename_formula] in room;rewrite (service_ren w S) in room.
 eapply(with_history _ _ _ _ _ _ _ (Var 0));[exact room|exact(transitive _ _ _ _ (and_left _ _ _ hereF)(m _ B))| | |exact(and_right _ _ _ (and_right _ _ _ hereF))].
 - unfold RoundBudget.table_bound,ArithmeticFiniteSetActions.capacity;unfold sh;rewrite <-(store_ren w S);exact(m _ C).
 - unfold sh;rewrite <-(service_ren w S);exact(and_left _ _ _ (and_right _ _ _ hereF)).
Qed.
Definition read G M w n d s h Z (F:derives G(funded M w n d s h))
 (go:forall J f,ArithmeticSourceModelWitnesses.extends G J f->forall a,
 (forall i,i<5->derives J(Le(a i)(rn f M)))->
 derives J(actual(rn f w)(rn f n)(rn f d)(rn f s)(rn f h)(a 0)(a 1)(a 2)(a 3)(a 4))->derives J(rename_formula f Z)):derives G Z.
Proof. eapply(eliminate _ 5 M code [w;n;d;s;h] (fun _=>Zero) _ F);intros J f m a B P;unfold RoundLogic.call,code in P;rewrite actual_sub in P;exact(go _ _ m a B P). Qed.
