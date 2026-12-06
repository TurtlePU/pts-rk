(** Spend the physical slot on the actual retained declaration. The old
    body row pays the grade and the uncut annotation; the original cut and
    its two scope rows pay the substituted annotation. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticDevelopedRawValueBound ArithmeticProjectedRawInput
 ArithmeticTermTowerBounds ArithmeticBinaryConstructors ArithmeticCallBounds ArithmeticProductComparison ArithmeticAdditionOrder.
From ManuscriptPassTelescope Require Import LookupBanks.
From ManuscriptPassTelescope Require SurvivorStep.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews.
From ManuscriptOperandWeakening Require Install Conversion.
From ManuscriptCompactPrice Require Budget.
From ManuscriptPassCertificateCost Require Double.
From ManuscriptRoundPropagation Require Room.
From ManuscriptDeletionWalk Require Import Invariant Services Rules Abstraction Binder AbstractionView LambdaRule.
From ManuscriptCompactBinder Require Charge Lambda.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G a b:=(derives G(Le a b)).
Local Ltac part h:=first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in part r].
Definition carried(w:RoundLogic.env):=[w 3;w 4;w 9;w 7;w 8].

Lemma price_fields G p a w t v z l
 (env:derives G(fixed p))(base:le G(it 108 v)z)
 (inputs:Install.fit G(it 34 v)[w 1;w 5;a 5])
 (grade:le G(a 9)(Budget.price z l))(fund:Install.fit G(Budget.price z l)(carried w))
 (site:SurvivorStep.site G(bank p)(w 1)(w 2)(a 1)(w 3)(w 5)(t 5)(a 5)(t 0))
 (physical:derives G(shifts p a w t))
 (ty:derives G(LookupBanks.rows(bank p)8 Shift[Zero;w 7;t 7])):
 Install.fit G(Budget.price z(Succ l))(Lambda.fields a w t).
Proof.
 pose(raw:=raw_banks _ p env).
 assert(su:ArithmeticProjectedRawInput.scoped G(w 1)(w 5)).
 { exists(bank p 2),(bank p 3);split;[exact(model_at raw 2 ltac:(simpl;auto 8))|exact(SurvivorStep.operand site)]. }
 assert(st:ArithmeticProjectedRawInput.scoped G(Succ(w 1))(a 5)).
 { exists(bank p 4),(bank p 5);split;[exact(model_at raw 4 ltac:(simpl;tauto))|exact(SurvivorStep.before site)]. }
 pose(I:=Install.at_field _ _ _ inputs).
 pose(cut:=ArithmeticDevelopedRawValueBound.at_value G(bank p 4)(bank p 5)(it 32 v)(w 1)(w 2)(w 5)(a 5)(t 0)
  (model_at raw 4 ltac:(simpl;tauto))(SurvivorStep.declaration site)su st(SurvivorStep.cut site)(I 0)(I 1)(I 2)).
 assert(start:le G z(Budget.price z l)).
 { eapply transitive;[apply Budget.seed|];apply Double.mono,ArithmeticAdditionOrder.right_monotone,ArithmeticProductComparison.monotone;
   [apply reflexive|apply zero]. }
 pose(tag:=transitive _ _ _ _ base start).
 pose(total:=transitive _ _ _ _(ArithmeticTermTowerBounds.height_monotone 34 108 ltac:(lia) G v)tag).
 pose(T:=LookupBanks.copy _ _ raw 8 10 ltac:(simpl;tauto)ltac:(simpl;tauto)(zw _ _ raw)_ _ ty).
 apply(Charge.advance _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (model_at raw 10 ltac:(simpl;tauto))(and_left _ _ _ physical)T).
 repeat match goal with |-Install.fit _ _ (_::_)=>apply Conversion.cons_fit | |-Install.fit _ _ []=>exact(Conversion.nil_fit _ _)end;
 first[exact(transitive _ _ _ _ (I 0)total)|exact grade|exact(transitive _ _ _ _ (I 1)total)|exact(transitive _ _ _ _ cut tag)|apply fund;cbn;tauto].
Qed.

Lemma price G p a w t v z l
 (data:LambdaRule.packet G p a w)(old:le G(p 0)v)(active:le G(w 5)(it 32 v))
 (seed:le G(it 108 v)z)(fund:Install.fit G(Budget.price z l)(carried w))
 (site:SurvivorStep.site G(bank p)(w 1)(w 2)(a 1)(w 3)(w 5)(t 5)(a 5)(t 0))
 (physical:derives G(shifts p a w t))
 (ty:derives G(LookupBanks.rows(bank p)8 Shift[Zero;w 7;t 7])):
 Install.fit G(Budget.price z(Succ l))(Lambda.fields a w t).
Proof.
 destruct data as [[[[env parent]rank]body]fits].
 pose(req:=and_left _ _ _ parent).
 assert(depth_eq:derives G(Eq(a 0)(Succ(w 1))))by(part req).
 pose(n0:=ArithmeticCallBounds.forget_successor _ _ _(Workspace.field _ _ _ _ _ 0 body)).
 pose(n:=ArithmeticCallBounds.forget_successor _ _ _(left_equality _ _ _ _ depth_eq n0)).
 pose(before:=transitive _ _ _ _(ArithmeticCallBounds.forget_successor _ _ _
   (ArithmeticBinaryConstructors.second_bound G GExtend(a 1)(a 5)))(Workspace.field _ _ _ _ _ 1 body)).
 pose(grade:=transitive _ _ _ _(ArithmeticCallBounds.forget_successor _ _ _
   (ArithmeticBinaryConstructors.second_bound G GExtend(a 2)(a 9)))(Workspace.field _ _ _ _ _ 2 body)).
 pose(env0:=transitive _ _ _ _ old(ArithmeticTermTowerBounds.increasing 34 G v)).
 eapply price_fields;[exact env|exact seed| | |exact fund|exact site|exact physical|exact ty].
 - apply Conversion.cons_fit;[exact(transitive _ _ _ _ n env0)|apply Conversion.cons_fit].
   + exact(transitive _ _ _ _ active(ArithmeticTermTowerBounds.increasing 2 G(it 32 v))).
   + apply Conversion.cons_fit;[exact(transitive _ _ _ _ before env0)|apply Conversion.nil_fit].
 - eapply transitive;[exact grade|];eapply transitive;[exact old|].
   eapply transitive;[apply (ArithmeticTermTowerBounds.increasing 108)|];eapply transitive;[exact seed|].
   eapply transitive;[apply Budget.seed|];apply Double.mono,ArithmeticAdditionOrder.right_monotone,ArithmeticProductComparison.monotone;
   [apply reflexive|apply zero].
Qed.

Theorem write G p a w t v z l B R V H y
 (data:LambdaRule.packet G p a w)(old:le G(p 0)v)(active:le G(w 5)(it 32 v))
 (base:le G(it 108 v)z)(seed:le G z(it 688 v))(depth:le G(Succ l)z)
 (fund:Install.fit G(Budget.price z l)(carried w))
 (ur:le G(Room.raw v)(p 12))(xr:le G(Room.six v)(p 14))(yr:le G(Room.marks v)(p 16))
 (shape:derives G(shapes a w t))(wire:derives G(wires p a w t))(physical:derives G(shifts p a w t))
 (ih:derives G(goal p(body_row a)))
 (site:SurvivorStep.site G(bank p)(w 1)(w 2)(a 1)(w 3)(w 5)(t 5)(a 5)(t 0))
 (raw:derives G(model B R(Succ B)))(six:derives G(TypingProgram.model V R(Succ B)H))
 (decl:derives G(fact H(Succ V)Code[w 1;t 0;y]))
 (ty:derives G(LookupBanks.rows(bank p)8 Shift[Zero;w 7;t 7])):
 derives G(answer p(coords intro_lam a)w).
Proof.
 pose(fit:=price G p a w t v z l data old active base fund site physical ty).
 destruct(Charge.at_slot G v z(Succ l)seed depth)as [[r s]m].
 destruct data as [[[[env parent]rank]body]fits].
 exact(Lambda.write G p a w t _ B R V H y env parent shape rank wire physical ih fits site raw six decl ty fit
  (transitive _ _ _ _ r ur)(transitive _ _ _ _ s xr)(transitive _ _ _ _ m yr)).
Qed.
Print Assumptions price.
Print Assumptions write.

Theorem from_fields G p a w t v z l B R V H y
 (data:LambdaRule.packet G p a w)(sources:Install.fit G(it 34 v)[w 1;w 5;a 5])
 (grade:le G(a 9)(Budget.price z l))
 (base:le G(it 108 v)z)(seed:le G z(it 688 v))(depth:le G(Succ l)z)
 (fund:Install.fit G(Budget.price z l)(carried w))
 (ur:le G(Room.raw v)(p 12))(xr:le G(Room.six v)(p 14))(yr:le G(Room.marks v)(p 16))
 (shape:derives G(shapes a w t))(wire:derives G(wires p a w t))(physical:derives G(shifts p a w t))
 (ih:derives G(goal p(body_row a)))
 (site:SurvivorStep.site G(bank p)(w 1)(w 2)(a 1)(w 3)(w 5)(t 5)(a 5)(t 0))
 (raw:derives G(model B R(Succ B)))(six:derives G(TypingProgram.model V R(Succ B)H))
 (decl:derives G(fact H(Succ V)Code[w 1;t 0;y]))
 (ty:derives G(LookupBanks.rows(bank p)8 Shift[Zero;w 7;t 7])):
 derives G(answer p(coords intro_lam a)w).
Proof.
 destruct data as [[[[env parent]rank]body]fits].
 pose(fit:=price_fields G p a w t v z l env base sources grade fund site physical ty).
 destruct(Charge.at_slot G v z(Succ l)seed depth)as [[r s]m].
 exact(Lambda.write G p a w t _ B R V H y env parent shape rank wire physical ih fits site raw six decl ty fit
  (transitive _ _ _ _ r ur)(transitive _ _ _ _ s xr)(transitive _ _ _ _ m yr)).
Qed.
Print Assumptions from_fields.
