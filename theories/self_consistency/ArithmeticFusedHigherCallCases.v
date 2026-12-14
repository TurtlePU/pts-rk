(** Split the newly consumed operand. Arbitrary-grade non-lambdas use the
    guarded worker. Low-grade lambdas use the rank-two worker. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticDiscreteOrder ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticCheckerProgram ArithmeticFusedHigherReturnCost ArithmeticFusedHigherRankTwoHistory ArithmeticSourceBinderOffsets ArithmeticFusedOuterSourceSelect
 ArithmeticSourceTypedEndpoint ArithmeticParallelPassObservation ArithmeticTypedSourceParallelContractum ArithmeticFusedZeroFrameWitnesses ArithmeticGuardedOperandCases
 ArithmeticGuardedArgumentEndpoint ArithmeticGuardedArgumentSelection ArithmeticGuardedSourceArgument ArithmeticFusedHigherNeutralRaw.
Module ArithmeticFusedHigherCallCases.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation one:=(Succ Zero). Local Abbreviation two:=(Succ one). Local Abbreviation rn:=rename_term. Local Abbreviation tower:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation arg:=ArithmeticSourceBinderOffsets.input. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation inc:=ArithmeticFusedHigherReturnCost.room.
Local Abbreviation work:=ArithmeticFusedOuterSourceSelect.work. Local Abbreviation frm:=ArithmeticParallelPassObservation.frame.
Local Abbreviation run:=ArithmeticTypedSourceParallelContractum.next. Local Abbreviation typed:=ArithmeticSourceTypedEndpoint.typed. Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move.
Local Abbreviation lam:=ArithmeticTypedEnvironmentSyntax.lambda. Local Abbreviation guarded:=ArithmeticGuardedArgumentEndpoint.input.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h) in field r].
Definition data P N q n D A U a av t C c v u z L M r i:=And (conditions P)(And (inc N v)(And (Le (syntax_bound P) v)(And (Le (normal_bound P) v)
 (And (arg P n D U A a av)(And (work true P n D A t C c)(And (frm q)(And (run q n t U L r u)(And (run q n C U M r z)(Eq r (Succ i)))))))))).
Lemma data_ren P N q n D A U a av t C c v u z L M r i f:rename_formula f (data P N q n D A U a av t C c v u z L M r i)=data
 (rename_parameters f P)(rename_parameters f N)(ArithmeticParallelPassObservation.ren f q)(rn f n)(rn f D)(rn f A)(rn f U)(rn f a)(rn f av)(rn f t)(rn f C)(rn f c)
 (rn f v)(rn f u)(rn f z)(rn f L)(rn f M)(rn f r)(rn f i).
Proof. unfold data;cbn [rename_formula];rewrite conditions_rename,ArithmeticFusedHigherReturnCost.room_ren,ArithmeticSourceBinderOffsets.input_ren,ArithmeticFusedOuterSourceSelect.work_ren,
 ArithmeticParallelPassObservation.frame_rename,!ArithmeticTypedSourceParallelContractum.next_rename;reflexivity. Qed.
Definition neutral_input:=ArithmeticFusedHigherNeutralRaw.guarded_input.
Definition neutral G P N q n D A U a av t C c v u z L M r i (d:derives G (data P N q n D A U a av t C c v u z L M r i))(nl:derives G (Not (lam U))):
 derives G (typed N n D u z c).
Proof.
 pose (input:=neutral_input G P n D A U a av t C c ltac:(field d) ltac:(field d) nl).
 pose (w:=ArithmeticGuardedSourceArgument.price G P n D A t C U c a av v input ltac:(field d) ltac:(field d)).
 assert (big:derives G (Le (tower 4781 v)(tower 10000 v))) by (apply ArithmeticTermTowerBounds.height_monotone,Nat.leb_le;vm_compute;reflexivity).
 assert (room:derives G (inc N v)) by (field d).
 eapply ArithmeticGuardedArgumentSelection.at_destination;[field d|field room|field d| |exact input|field d|field d].
 apply and_intro;[|apply and_intro];eapply transitive;[exact w|eapply transitive;[exact big|field room]|exact w|eapply transitive;[exact big|field room]|exact w|eapply transitive;[exact big|field room]].
Defined.
Definition low G P N q n D A U a av t C c v u z L M r i (d:derives G (data P N q n D A U a av t C c v u z L M r i))(below:derives G (Le av one)):
 derives G (typed N n D u z c).
Proof. eapply ArithmeticFusedHigherRankTwoHistory.run;first [field d|exact below]. Defined.
Definition dispatch G P N q n D A U a av t C c v u z L M r i (d:derives G (data P N q n D A U a av t C c v u z L M r i))
 (higher:forall J f B b,mv G J f->derives J (Eq (rn f U)(binary TLam B b))->
 derives J (Imp (Le two (rn f av))(typed (rename_parameters f N)(rn f n)(rn f D)(rn f u)(rn f z)(rn f c)))):
 derives G (typed N n D u z c).
Proof.
 assert (src:derives G (arg P n D U A a av)) by (field d).
 eapply ArithmeticGuardedOperandCases.choose;[field d|exact (and_left _ _ _ (and_left _ _ _ src))| |].
 - intros J f move nl;rewrite ArithmeticSourceTypedEndpoint.typed_ren. pose proof (move _ d) as ds;rewrite data_ren in ds.
   eapply neutral;[exact ds|exact nl].
 - intros J f B b move head;rewrite ArithmeticSourceTypedEndpoint.typed_ren. pose proof (move _ d) as ds;rewrite data_ren in ds.
   eapply or_elim;[exact (ArithmeticDiscreteOrder.compare J (rn f av) one)|eapply low;[apply under;exact ds|apply here]|
   eapply imp_elim;[apply under;exact (higher J f B b move head)|apply here]].
Defined.
End ArithmeticFusedHigherCallCases.
Print Assumptions ArithmeticFusedHigherCallCases.dispatch.
