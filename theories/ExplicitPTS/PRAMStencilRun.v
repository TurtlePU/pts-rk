From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetExchange NetControl NetCircuit NetBatch PRAMStencil PRAMSourceTape PRAMGeneratorMachine PRAMScriptCost PRAMScriptAssembly PRAMStencilScript PRAMWireGrade PRAMStepScript PRAMStencilBudget.
Import ListNotations.
Section Driver.
Context {e:engine} (op:nat->nat) (H:available e op).
Local Notation run:=(@executes e).
Definition executes_at q:=forall f w k m,linear q=true->concrete q=true->
 funded op q f k->Forall copyable w->agents(environment f w)<=m->
 run (emit q) (environment f w) (build q f w) (effort q k m).
Lemma repeat_at c init body:executes_at init->executes_at body->executes_at (loop c init body).
Proof.
 intros Seed Body f w k m L C F W M.
 pose proof (funded_numeric _ _ _ _ F) as N.
 pose proof (proj1 (andb_true_iff _ _) C) as [Ci Cb].
 assert(Li:linear init=true /\ linear body=true) by (cbn [linear] in L;repeat rewrite andb_true_iff in L;tauto).
 destruct Li as [Li Lb]. destruct F as [Clock [Levels [Fin Fb]]].
 destruct Clock as [[Word Arith] [Port [U Count]]].
 set (E:=environment f w). set(a:=accumulate body f w (build init f w)).
 set (r:=row_size c init body k m).
 assert(Ca:forall j,j<=read f c->copyable(a j)).
 { intros j;induction j;intro J;[apply (output_copy _ Ci _ _ W)|].
   apply (output_copy _ Cb);constructor;[apply IHj;lia|exact W]. }
 assert(Size:forall j,j<=read f c->agents(a j)<=space (loop c init body) k m).
 { intros;apply (partial_space _ _ _ _ _ _ _ _ L N M H0). }
 assert(State:forall j,j<=read f c->agents(state j E (a j))<=r).
 { intros j J;destruct(Levels j J);specialize(Size j J);unfold r,row_size;cbn [state agents];fold E in M;lia. }
 assert(Work:forall j,j<read f c->run (repeat_step (emit body)) (state j E (a j)) (state (S j) E (a (S j)))
    (300*(1+r)+effort body k r+k)).
 { intros j J;assert(T:agents(environment (j::f) (a j::w))<=r).
   { specialize(State j ltac:(lia));unfold E in State;cbn [environment state agents map chain] in *;unfold r,row_size in *;lia. }
   specialize (Body (j::f) (a j::w) k r Lb Cb (Fb j J) ltac:(constructor;auto;apply Ca;lia) T).
   destruct(Levels j ltac:(lia));eapply weaken;[exact (step_at op H (emit body) j f w (a j) _ _ W (Ca j ltac:(lia)) Body)|].
   specialize(State j ltac:(lia));fold E;lia. }
 specialize(Seed f w k m Li Ci Fin W M).
 pose proof(seed_at _ f w _ _ W Seed) as Init.
 pose proof(clock_at op H c f w W) as Clock.
 pose proof(iterate_array (repeat_step (emit body)) (fun j=>state j E (a j)) _ _ Work) as Iter.
 pose proof(@output_at e (read f c) E (a (read f c)) (env_copy f w W)) as Out.
 pose proof(wire_fee op c f w) as Fee.
 eapply weaken.
 - eapply seq;[apply fan;[apply env_copy;exact W|exact Clock|exact Init]|apply seq with(y:=state (read f c) E (a (read f c)));[exact Iter|exact Out]].
 - cbn [effort];fold r.
   assert(Prod:read f c*(300*(1+r)+effort body k r+k+2)<=k*(305*(1+r)+k+effort body k r)).
   { apply Nat.mul_le_mono;[exact Count|lia]. }
   assert(Row:m<=r)by(unfold r,row_size;lia).
   pose proof(Nat.mul_le_mono_l _ _ (copies c) M) as Draw.
   specialize(State (read f c) ltac:(lia));fold E in M,Fee,Draw |- *.
   clear -Prod Row M U Fee Arith State Draw;lia.
Qed.
Theorem generator q:executes_at q.
Proof.
 induction q.
 all: try solve [now apply repeat_at].
 all: intros f w k m L C F W M;pose proof(env_copy f w W) as E.
 - eapply weaken;[apply fixed_tree,E|cbn [effort];lia].
 - destruct F as [D A];eapply weaken;[exact (arithmetic_at op H x f w W)|cbn [effort];pose proof(wire_fee op x f w);nia].
 - destruct F as [[D A] [T [P U]]];eapply weaken;[exact (clock_at op H x f w W)|cbn [effort];pose proof(wire_fee op x f w);nia].
 - eapply weaken;[apply project_wire,W|cbn [effort];lia].
 - apply andb_true_iff in L as [La Lb];apply andb_true_iff in C as [Ca Cb];destruct F as [Fa Fb].
   eapply weaken;[apply fan;[exact E|apply (IHq1 f w k m);assumption|apply (IHq2 f w k m);assumption]|cbn [effort];lia].
 - apply andb_true_iff in L as [La Lb];apply andb_true_iff in C as [Ca Cb];destruct F as [Fa Fb].
   pose proof(resident _ f w k m La (funded_numeric op _ _ _ Fa) M) as T.
   eapply weaken;[eapply seq;[apply fan;[exact E|apply (IHq1 f w k m);assumption|apply (IHq2 f w k m);assumption]|apply join_trees,(output_copy _ Ca _ _ W)]|cbn [effort];lia].
 - apply andb_true_iff in L as [La Lb];apply andb_true_iff in C as [Ca Cb];destruct F as [[D A] [Fa Fb]].
   pose proof(wire_fee op x f w) as Fee;pose proof(arithmetic_at op H x f w W) as Val.
   cbn [build];destruct(read f x=?0) eqn:B.
   + apply Nat.eqb_eq in B. assert(Z:num f x=Nil)by(unfold num;rewrite B;reflexivity).
     eapply weaken;[eapply seq;[apply fan;[exact E|exact Val|apply identity]|rewrite Z;apply zero_choice,(IHq1 f w k m);assumption]|cbn [effort];nia].
   + apply Nat.eqb_neq in B. eapply weaken;[eapply seq;[apply fan;[exact E|exact Val|apply identity]|apply positive_choice;[apply number_copy|apply number_positive;lia|apply (IHq2 f w k m);assumption]]|cbn [effort];nia].
Qed.
End Driver.
