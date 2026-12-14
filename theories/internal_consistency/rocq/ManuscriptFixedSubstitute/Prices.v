(** Fixed heights measured from the maximum of the two source widths. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticOrderDeductions ArithmeticCheckerFacts
 ArithmeticCheckerProgram ArithmeticTermTowerBounds ArithmeticRawSubstitutionModelSyntax ArithmeticShiftEnvelopes
 ArithmeticSerializationBounds ArithmeticScopeCarrier ArithmeticSubstitutionTransportCarrier ArithmeticFiniteSetActions.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptErasureSubstitute Require Frame.
From ManuscriptErasureLifting Require Donor.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Opaque ArithmeticTermTowerBounds.iterate.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Definition donor:=320. Definition seed:=576. Definition answer:=1088.
Definition base:=1344. Definition scopes:=1600. Definition shifts:=1856.
Definition raw:=2112. Definition six:=2368. Definition storage:=2376.

Lemma fee G (op:term->term) a b z
 (subst:forall t,subst_term(fun _=>t)(op(Var 0))=op t)
 (fits:ArithmeticTermTowerBounds.height(op(Var 0))+a<=b):
 derives G(Le(op(it a z))(it b z)).
Proof.
 pose proof(ArithmeticTermTowerBounds.expression_bound(op(Var 0))G(fun _=>it a z)(it a z)(fun _=>reflexive _ _))as h.
 rewrite subst,<-ArithmeticTermTowerBounds.iterate_add in h.
 exact(transitive _ _ _ _ h(ArithmeticTermTowerBounds.height_monotone _ _ fits _ _)).
Qed.

Theorem donor_price G z:derives G(Le(Donor.width(Add z z))(it donor z)).
Proof.
 eapply transitive;[apply Donor.width_height|].
 eapply transitive;[apply ArithmeticTermTowerBounds.monotone;exact(ArithmeticTermTowerBounds.sum_bound G z z z(reflexive _ _)(reflexive _ _))|].
 rewrite <-ArithmeticTermTowerBounds.iterate_add;apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia.
Qed.

(** The source tables occupy slots 1 to 4. Tables at the eight fixed widths
    are independent witnesses supplied in q. The final donor uses q7,q8. *)
Definition layout z V H W R (q:nat->term) (j:nat):term:=match j with
 |0|6=>it donor z |1=>V|2=>H|3=>W|4=>R
 |10=>it answer z|11=>q 0|12=>it six z|13=>q 1|14=>it base z|15=>q 2
 |16=>it scopes z|17=>q 3|18=>it shifts z|19=>q 4|20=>it raw z|21=>q 5
 |22=>it seed z|23=>q 6|24=>q 7|25=>q 8|26=>z|_=>Zero end.
Definition model_row r:=match r with
 |Frame.source_six|Frame.source_raw|Frame.answer_raw|Frame.target_six|Frame.base_raw|Frame.scope_raw|
  Frame.shift_raw|Frame.target_raw|Frame.seed_raw=>true|_=>false end.

Lemma geometry G z V H W R q r (numerical:model_row r=false)
 (v:derives G(Le V z))(w:derives G(Le W z)):derives G(Frame.row(layout z V H W R q)r).
Proof.
 destruct r;try discriminate;cbn[Frame.row layout].
 1,2:eapply transitive;[first[exact v|exact w]|apply ArithmeticTermTowerBounds.increasing].
 1:apply reflexive.
 all:try solve[unfold Workspace.price;rewrite <-ArithmeticTermTowerBounds.iterate_add;apply ArithmeticTermTowerBounds.height_monotone;abstract(vm_compute;lia)].
 all:try solve[apply ArithmeticTermTowerBounds.height_monotone;abstract(vm_compute;lia)].
 all:match goal with |- derives _ (Le (?op (it ?i ?root)) (it ?j ?root)) =>
   apply(fee G op i j root);[intro t;first[apply ArithmeticRawSubstitutionModelSyntax.target_subst|
    apply ArithmeticShiftEnvelopes.limit_subst|apply ArithmeticScopeCarrier.scope_limit_subst|
    apply ArithmeticSubstitutionTransportCarrier.limit_subst|apply ArithmeticSerializationBounds.limit_subst]|
    abstract(vm_compute;lia)] end.
Qed.
Lemma table_price G z b (fits:derives G(Le b(it six z))):
 derives G(Le(ArithmeticFiniteSetActions.capacity(Succ b))(it storage z)).
Proof.
 pose proof(ArithmeticTermTowerBounds.expression_bound(ArithmeticFiniteSetActions.capacity(Succ(Var 0))) G(fun _=>b)(it six z)(fun _=>fits))as h.
 eapply transitive;[exact h|];rewrite <-ArithmeticTermTowerBounds.iterate_add;apply ArithmeticTermTowerBounds.height_monotone;abstract(vm_compute;lia).
Qed.
Theorem source_slot G z:derives G(Le(it storage z)(it 5760 z)).
Proof. apply ArithmeticTermTowerBounds.height_monotone;abstract(vm_compute;lia). Qed.
Print Assumptions geometry.
Print Assumptions donor_price.
Print Assumptions source_slot.
