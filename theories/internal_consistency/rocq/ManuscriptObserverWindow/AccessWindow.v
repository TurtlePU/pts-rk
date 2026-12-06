(** Recheck membership and lookup in a fixed window from just the root's
    three field bounds. Both recursive calls decrease the first field. *)
From Stdlib Require Import List Lia.
From ManuscriptObservationCost Require Import RowInduction.
From ManuscriptObserverWindow Require Import FormationWindow AccessCases.
From ObserverExpansion Require Rows.
From PTSrk.FiniteObservations Require LookupSpine ArgumentSelection.
From PTSrk.SelfConsistency Require Import ArithmeticPairDeductions ArithmeticBinaryConstructors ArithmeticCallBounds
 ArithmeticTermTowerBounds ArithmeticHornModelSubstitution ArithmeticLeastModelSubstitution ArithmeticFactTransport.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Local Abbreviation row V H:=(fact H(Succ V)).
Local Abbreviation cell:=(binary GExtend).
Definition tables (e:env):=And(ObservationProgram.model(e 0)(e 2)(e 3)(e 1))(receiver e).
Lemma tables_sub e:subst_formula e(tables Var)=tables e.
Proof. unfold tables;cbn[subst_formula];rewrite receiver_sub;unfold ObservationProgram.model;rewrite ArithmeticLeastModelSubstitution.least_subst,ArithmeticHornModelSubstitution.relative_operator_subst;reflexivity. Qed.
Lemma tables_ren e f:rename_formula f(tables e)=tables(act f e).
Proof. unfold tables,receiver;cbn[rename_formula];rewrite !ArgumentSelection.model_rename,ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.
Definition fields (b:bool) (h i q:term):=if b then [h;i;q] else [h;q].
Definition op (b:bool):=if b then Lookup else Maximum.
Definition entry b e h i q:=Imp(row(e 0)(e 1)(op b)(fields b h i q))
 (Imp(Le h(e 8))(Imp(Le i(e 8))(Imp(Le q(e 8))(row(e 4)(e 5)(op b)(fields b h i q))))).
Definition schema b:=entry b (fun i=>Var(3+i))(Var 2)(Var 1)(Var 0).
Definition prior:=BoundedWalk.past(BoundedWalk.both 2 schema).
Lemma matrix b e d v:BoundedWalk.instance 2 schema b e d v=entry b e d(v 1)(v 0).
Proof. destruct b;unfold BoundedWalk.instance,schema,entry;cbn [subst_formula];rewrite !fact_subst;reflexivity. Qed.
Lemma earlier G b e h i q d (I:derives G(prior e d))(lt:derives G(Le(Succ h)d))
 (P:derives G(row(e 0)(e 1)(op b)(fields b h i q)))(left:derives G(Le h(e 8)))(idx:derives G(Le i(e 8)))(tok:derives G(Le q(e 8)))
 (room:derives G(Le i(e 0))):derives G(row(e 4)(e 5)(op b)(fields b h i q)).
Proof.
 pose(v:=fun k=>nth k [q;i] Zero).
 assert (fit:forall j,j<2->derives G(Le(v j)(e 0))).
 { intros [|[|j]] l;try lia;[destruct b;[exact(Rows.within _ _ _ _ _ 2 P)|exact(Rows.within _ _ _ _ _ 1 P)]|exact room]. }
 pose proof(BoundedWalk.child _ 2 schema b e d h v I lt fit) as s;rewrite matrix in s.
 exact(imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ s P) left) idx) tok).
Qed.
Lemma shifted G e d J f (move:Rows.extends G J f)(M:derives G(tables e))(I:derives G(prior e d)):
 (derives J(tables(act f e))*derives J(prior(act f e)(rn f d)))%type.
Proof. split;[rewrite <-tables_ren;exact(move _ M)|unfold prior;rewrite <-BoundedWalk.past_ren;exact(move _ I)]. Qed.
Local Ltac subbound bound eq := eapply transitive;[|exact bound];eapply right_equality;[exact eq|apply ArithmeticCallBounds.forget_successor;
 first [apply ArithmeticPairDeductions.left_bound|apply ArithmeticPairDeductions.right_bound|apply ArithmeticBinaryConstructors.first_bound|apply ArithmeticBinaryConstructors.second_bound]].
Local Ltac receive T:=exact(and_left _ _ _ (and_right _ _ _ T)).
Local Ltac room T:=exact(and_right _ _ _ (and_right _ _ _ T)).
Lemma member_step G e d q (M:derives G(tables e))(I:derives G(prior e d))(P:derives G(row(e 0)(e 1) Maximum[d;q]))
 (D:derives G(Le d(e 8)))(Q:derives G(Le q(e 8))):derives G(row(e 4)(e 5) Maximum[d;q]).
Proof.
 eapply AccessCases.member;[exact(and_left _ _ _ M)|exact P| |].
 - intros J f x xs mv eq t;rewrite fact_rename. destruct(shifted _ _ _ _ _ mv M I) as [tbl past].
   assert(h:derives J(Le x(rn f(e 8)))) by (subbound (mv _ D) eq).
   assert(l:derives J(Le xs(rn f(e 8)))) by (subbound (mv _ D) eq).
   eapply (ArithmeticFactTransport.transport _ _ _ _ [pair_term x xs;x]);[repeat split;first[exact eq|exact t|exact tt]|].
   eapply Rows.head_member;[receive tbl|room tbl|cbn[Rows.fits];repeat split;assumption].
 - intros J f x xs t mv eq root sub;rewrite fact_rename. destruct(shifted _ _ _ _ _ mv M I) as [tbl past].
   assert(h:derives J(Le x(rn f(e 8)))) by (subbound (mv _ D) eq).
   assert(l:derives J(Le xs(rn f(e 8)))) by (subbound (mv _ D) eq).
   assert(a:derives J(Le t(rn f(e 8)))) by (eapply left_equality;[apply symmetry;exact root|exact(mv _ Q)]).
   eapply (ArithmeticFactTransport.transport _ _ _ _ [pair_term x xs;t]);[repeat split;first[exact eq|exact root|exact tt]|].
   eapply Rows.tail_member;[receive tbl|room tbl|cbn[Rows.fits];repeat split;assumption|].
   eapply (earlier J false (act f e) xs Zero t _ past);[eapply right_equality;[exact eq|apply ArithmeticPairDeductions.right_bound]|exact sub|exact l|apply zero|exact a|apply zero].
Qed.
Lemma lookup_room G B W h i q (s:Rows.room G W B)(H:derives G(Le h B))(I:derives G(Le i B))(Q:derives G(Le q B)):
 derives G(Le(invoke Lookup[h;i;q])W).
Proof. assert(F:Rows.fits G B [h;i;q]) by (cbn[Rows.fits];repeat split;assumption).
 eapply transitive;[Rows.charge G B [h;i;q] F (invoke Lookup[Var 0;Var 1;Var 2])|exact s]. Qed.
Lemma lookup_step G e d i q (M:derives G(tables e))(I:derives G(prior e d))(P:derives G(row(e 0)(e 1) Lookup[d;i;q]))
 (D:derives G(Le d(e 8)))(N:derives G(Le i(e 8)))(Q:derives G(Le q(e 8))):derives G(row(e 4)(e 5) Lookup[d;i;q]).
Proof.
 eapply AccessCases.lookup;[exact(and_left _ _ _ M)|exact P| |].
 - intros J f xs tail t mv eq idx tok sub;rewrite fact_rename. destruct(shifted _ _ _ _ _ mv M I) as [tbl past].
   assert (x:derives J(Le xs(rn f(e 8)))) by (subbound (mv _ D) eq).
   assert (u:derives J(Le tail(rn f(e 8)))) by (subbound (mv _ D) eq).
   assert (a:derives J(Le t(rn f(e 8)))) by (eapply left_equality;[apply symmetry;exact tok|exact(mv _ Q)]).
   eapply (ArithmeticFactTransport.transport _ _ _ _ [cell tail xs;Zero;t]);[repeat split;first[exact eq|exact idx|exact tok|exact tt]|].
   eapply Rows.lookup_at_zero;[receive tbl|room tbl|cbn[Rows.fits];repeat split;assumption|].
   eapply (earlier J false (act f e) xs Zero t _ past);[eapply right_equality;[exact eq|apply ArithmeticBinaryConstructors.second_bound]|exact sub|exact x|apply zero|exact a|apply zero].
 - intros J f xs tail j t mv eq idx tok sub;rewrite fact_rename. destruct(shifted _ _ _ _ _ mv M I) as [tbl past].
   assert (u:derives J(Le tail(rn f(e 8)))) by (subbound (mv _ D) eq).
   assert (a:derives J(Le t(rn f(e 8)))) by (eapply left_equality;[apply symmetry;exact tok|exact(mv _ Q)]).
   assert (num:derives J(Le(Succ j)(rn f(e 8)))) by (eapply left_equality;[apply symmetry;exact idx|exact(mv _ N)]).
   eapply (ArithmeticFactTransport.transport _ _ _ _ [cell tail xs;Succ j;t]);[repeat split;first[exact eq|exact idx|exact tok|exact tt]|].
   eapply LookupSpine.push_old;[receive tbl| |].
   + eapply (earlier J true (act f e) tail j t _ past);[eapply right_equality;[exact eq|apply ArithmeticBinaryConstructors.first_bound]|
     exact sub|exact u|apply ArithmeticCallBounds.forget_successor,num|exact a|exact(Rows.within _ _ _ _ _ 1 sub)].
   + eapply lookup_room;[room tbl|eapply left_equality;[apply symmetry;exact eq|exact(mv _ D)]|exact num|exact a].
Qed.
Lemma advance G e d b (M:derives G(subst_formula e(tables Var)))(I:derives G(prior e d)):
 derives G(BoundedWalk.instance 2 schema b e d Var).
Proof.
 rewrite matrix;rewrite tables_sub in M;do 4 apply imp_intro;destruct b.
 - eapply lookup_step;[do 4 apply under;exact M|do 4 apply under;exact I|do 3 apply under;apply here|do 2 apply under;apply here|apply under,here|apply here].
 - eapply member_step;[do 4 apply under;exact M|do 4 apply under;exact I|do 3 apply under;apply here|do 2 apply under;apply here|apply here].
Qed.
Theorem recheck G V H R m W T S n B b d i q (old:derives G(ObservationProgram.model V R m H))(new:derives G(ObservationProgram.model W S n T))
 (space:Rows.room G W B)(D:derives G(Le d B))(N:derives G(Le i B))(Q:derives G(Le q B))(idx:derives G(Le i V))
 (P:derives G(row V H (op b)(fields b d i q))):derives G(row W T (op b)(fields b d i q)).
Proof.
 pose(e:=parameters V H R m W T S n B).
 assert(small:forall b,bounded(schema b)) by (intro;unfold schema,entry;repeat first[apply fact_bounded|apply bounded_imp|apply bounded_le]).
 assert(tab:derives G(subst_formula e(tables Var))) by (rewrite tables_sub;exact(and_intro _ _ _ old (and_intro _ _ _ new space))).
 pose proof(BoundedWalk.all 2 schema (tables Var) small advance G e tab) as all0.
 pose proof(all_elim _ _ d all0) as ix;rewrite BoundedWalk.prop_inst in ix.
 pose(v:=fun k=>nth k [q;i] Zero).
 assert(fit:forall j,j<2->derives G(Le(v j)(e 0))).
 { intros [|[|j]] l;try lia;[destruct b;[exact(Rows.within _ _ _ _ _ 2 P)|exact(Rows.within _ _ _ _ _ 1 P)]|exact idx]. }
 pose proof(BoundedWalk.read _ 2 schema b e d v ix fit) as r;rewrite matrix in r.
 exact(imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ r P) D) N) Q).
Qed.
Print Assumptions recheck.
