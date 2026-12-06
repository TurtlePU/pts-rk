(** Original weakening by one actual declaration.  Only the two input
    judgments and their own measured proof keys enter the replay. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticShiftTotality ArithmeticShiftEnvelopes ArithmeticModelCarrier
 ArithmeticSourceModelWitnesses ArithmeticTermTowerBounds ArithmeticBinaryConstructors.
From SourceInduction Require OriginalPackets.
From ManuscriptCutOffset Require Price.
From ManuscriptFundedBoard Require Board.
From ManuscriptFormationHeight Require Depth.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptStandaloneWeak Require Input Site Prepare Allocate Output Scopes.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation phase:=Workspace.price.
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Definition checker W:=phase(phase W).
Definition source_width W V:=Allocate.width(phase(checker W))V.
Definition result W V a:=Output.packet(checker W)(a 9)(a 10)(a 3)(binary GExtend(a 1)(a 4))
 (Board.Q(source_width W V)(Site.height a))(Board.V(source_width W V)(Site.height a))(Site.height a).
Lemma moved W V a f:rename_formula f(result W V a)=result(rn f W)(rn f V)(act f a).
Proof. unfold result;rewrite Output.moved,Board.q_ren,Board.v_ren,ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.

Lemma select G P L S n t Z (raw:derives G(model P L(Succ P)))(dst:derives G(model(phase P)S(Succ(phase P))))
 (sc:derives G(row P L Scope[n;t]))
 (use:forall J f,mv G J f->forall x,derives J(row(phase(rn f P))(rn f S)Shift[Zero;rn f t;x])->derives J(rename_formula f Z)):derives G Z.
Proof.
 assert(room:derives G(Le(ArithmeticShiftEnvelopes.limit P)(phase P))).
 { eapply transitive;[apply Price.shifted|apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia]. }
 eapply ex_elim;[exact(ArithmeticShiftTotality.shift_total _ _ _ _ _ n Zero t raw dst room(zero _ _)sc)|].
 match goal with |-derives (?A::?J) _=>exact(use _ Datatypes.S(ArithmeticSourceModelWitnesses.under_binder G A)(Var 0)(and_right _ _ _(and_right _ _ _(here J A))))end.
Qed.
Record state G W R V H L S a :Type:=State {
 input:Input.source G W R V H a;raw:derives G(model W R(Succ W)); dim:derives G(Depth.model V H);
 middle:derives G(model(phase W)L(Succ(phase W))); target:derives G(model(checker W)S(Succ(checker W)));
 fits:derives G(Le S(OriginalPackets.capacity(checker W))); scoped:derives G(Scopes.pair(phase W)L(a 2)(a 9)(a 10))
}.
Arguments input {_ _ _ _ _ _ _ _} _.
Arguments raw {_ _ _ _ _ _ _ _} _.
Arguments dim {_ _ _ _ _ _ _ _} _.
Arguments middle {_ _ _ _ _ _ _ _} _.
Arguments target {_ _ _ _ _ _ _ _} _.
Arguments fits {_ _ _ _ _ _ _ _} _.
Arguments scoped {_ _ _ _ _ _ _ _} _.
Lemma move G J f W R V H L S a(m:mv G J f)(D:state G W R V H L S a):state J(rn f W)(rn f R)(rn f V)(rn f H)(rn f L)(rn f S)(act f a).
Proof.
 constructor;[exact(Input.move _ _ _ _ _ _ _ _ m(input D))| | | | |exact(m _ (fits D))|].
 - pose proof(m _ (raw D))as h;rewrite model_rename in h;exact h.
 - pose proof(m _ (dim D))as h;rewrite Depth.model_ren in h;exact h.
 - pose proof(m _ (middle D))as h;rewrite model_rename in h;exact h.
 - pose proof(m _ (target D))as h;rewrite model_rename in h;exact h.
 - pose proof(m _ (scoped D))as h;unfold Scopes.pair in h;cbn [rename_formula]in h;rewrite !fact_rename in h;exact h.
Qed.
Lemma store G W R V H L S a x A(D:state G W R V H L S a)
 (subject:derives G(row(checker W)S Shift[Zero;a 9;x]))(classifier:derives G(row(checker W)S Shift[Zero;a 10;A])):
 derives G(result W V a).
Proof.
 pose(le:=ArithmeticTermTowerBounds.increasing 256 G(phase W)).
 pose(copy:=fun op xs=>ArithmeticModelCarrier.original_fact G(phase W)(checker W)L S op xs le(middle D)(target D)).
 apply(Output.put _ _ _ _ _ _ _ _ _ S x A (target D)(fits D)subject classifier).
 exact(Prepare.from_shifts _ _ _ _ _ (Input.outputs a x A)(target D)(dim D)
 (Input.with_rows _ _ _ _ _ _ _ a x A (input D)(raw D)(target D)
 (transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 G W)le)
 (copy _ _(and_left _ _ _(scoped D)))(copy _ _(and_right _ _ _(scoped D)))subject classifier)).
Qed.
Lemma choose G W R V H L S a(D:state G W R V H L S a):derives G(result W V a).
Proof.
 eapply(select _ _ _ _ _ _ _ (middle D)(target D)(and_left _ _ _(scoped D)));intros J f m x left;rewrite moved.
 pose(E:=move _ _ _ _ _ _ _ _ _ _ m D).
 eapply(select _ _ _ _ _ _ _ (middle E)(target E)(and_right _ _ _(scoped E)));intros K g v A right;rewrite moved.
 pose proof(v _ left)as sh;rewrite fact_rename in sh.
 exact(store _ _ _ _ _ _ _ _ _ _ (move _ _ _ _ _ _ _ _ _ _ v E)sh right).
Qed.
Theorem from_typing G W R V H a (old:derives G(model W R(Succ W)))(md:derives G(Depth.model V H))
 (source:Input.source G W R V H a):derives G(result W V a).
Proof.
 eapply(OriginalPackets.at_model G(phase W));intros J f L m lf mr;rewrite moved.
 pose proof(m _ old)as src;rewrite model_rename in src.
 pose proof(m _ md)as height;rewrite Depth.model_ren in height.
 pose(E:=Input.move _ _ _ _ _ _ _ _ m source).
 pose(sc:=Scopes.from_tree _ _ _ _ _ _ _ _ _ _ src mr(Input.chosen E)(Input.number E)).
 eapply(OriginalPackets.at_model J(checker(rn f W)));intros K g S v bound dst;rewrite moved.
 pose proof(v _ src)as orig;rewrite model_rename in orig.
 pose proof(v _ mr)as mid;rewrite model_rename in mid.
 pose proof(v _ height)as cost;rewrite Depth.model_ren in cost.
 pose proof(v _ sc)as terms;unfold Scopes.pair in terms;cbn [rename_formula]in terms;rewrite !fact_rename in terms.
 exact(choose _ _ _ _ _ _ _ _ (State _ _ _ _ _ _ _ _ (Input.move _ _ _ _ _ _ _ _ v E)orig cost mid dst bound terms)).
Qed.
Print Assumptions from_typing.
