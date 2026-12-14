(** The local abstraction branch of the physical deletion walk. Reuse its
    receiving operand, the label shift read from the marks substitution,
    and the IH on the stored body. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors ArithmeticCallBounds ArithmeticSuccessorDeductions.
From ManuscriptPassTelescope Require Import LookupBanks.
From ManuscriptPassTelescope Require SurvivorStep.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews.
From ManuscriptPassVariableDeletion Require Contexts.
From ManuscriptOperandWeakening Require Install.
From ManuscriptCompactGuards Require Guards.
From ManuscriptDeletionWalk Require Import Invariant Services Rules Abstraction Binder AbstractionView.
From ManuscriptCompactBinder Require Charge Return.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation ext:=TypingProgram.extend.
Local Abbreviation le G a b:=(derives G(Le a b)).
Local Ltac part h:=first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in part r].
Definition fields(a w t:RoundLogic.env):=
 Charge.fields(w 1)(w 3)(w 4)(t 0)(a 9)(w 9)(t 5)(t 7)(w 8).
Lemma prepare G p a w t z B R V H y
 (fixed0:derives G(fixed p))(parent:derives G(inputs p(coords intro_lam a)w))
 (shape:derives G(shapes a w t))(rank:derives G(ranks p a))(wire:derives G(wires p a w t))
 (physical:derives G(shifts p a w t))
 (fits:forall i,i<16->le G(w i)(p 25))
 (site:SurvivorStep.site G(bank p)(w 1)(w 2)(a 1)(w 3)(w 5)(t 5)(a 5)(t 0))
 (raw:derives G(model B R(Succ B)))(six:derives G(TypingProgram.model V R(Succ B)H))
 (decl:derives G(fact H(Succ V)Code[w 1;t 0;y]))
 (type_shift:derives G(LookupBanks.rows(bank p)8 Shift[Zero;w 7;t 7]))
 (paid:Install.fit G z(fields a w t))(ur:le G(it 512 z)(p 12))(xr:le G(it 512 z)(p 14))
 (yr:le G(it 30 z)(p 16)):
 (derives G(frame p(body_row a)(Abstraction.state a w t)) *
  derives G(lifted p a w t) *
  (forall i,i<14->i<>9->le G(Abstraction.state a w t i)(p 25)))%type.
Proof.
 pose(F:=Install.at_field _ _ _ paid).
 pose(b:=raw_banks _ p fixed0);pose(local:=and_left _ _ _ parent).
 pose(dst:=model_at b 10 ltac:(simpl;tauto));pose(recv:=receiver _ p 0 _ eq_refl fixed0).
 pose(labels:=receiver _ p 1 _ eq_refl fixed0);pose(cap:=receiver _ p 12 _ eq_refl fixed0).
 pose(to_raw:=transitive _ _ _ _(ArithmeticTermTowerBounds.increasing 512 G z)ur).
 pose(to_write:=receiver _ p 7 _ eq_refl fixed0).
 pose(depth:=ArithmeticCallBounds.forget_successor _ _ _(F 0)).
 pose(domain:=transitive _ _ _ _(ArithmeticCallBounds.forget_successor _ _ _
  (ArithmeticBinaryConstructors.second_bound G StructuralCodes.GExtend(w 3)(t 0)))(F 1)).
 pose(er:=Guards.erasure G V H B R(p 12)(p 13)(p 14)(p 15)z(w 1)(t 0)y raw six dst recv
  (transitive _ _ _ _(ArithmeticTermTowerBounds.height_monotone 290 512 ltac:(lia) G z)ur)
  (transitive _ _ _ _(ArithmeticTermTowerBounds.height_monotone 290 512 ltac:(lia) G z)xr)depth domain decl).
 pose(eb:=transitive _ _ _ _(Guards.output_bound G z(t 0)y domain(and_right _ _ _ er))
  (transitive _ _ _ _(ArithmeticTermTowerBounds.height_monotone 32 512 ltac:(lia) G z)(transitive _ _ _ _ ur to_write))).
 pose(nu:=and_left _ _ _ rank).
 assert(prev:derives G(frame p(coords intro_lam a)w))by(part local).
 assert(op:derives G(operand p w))by(part local).
 assert(sm:Workspace.small G(fun i=>nth i[w 1;w 3;w 4;t 0;a 3;a 9;y]Zero)(p 22)).
 { pose(carry:=fun i(hi:i<16)=>transitive _ _ _ _(fits i hi)(receiver _ p 9 _ eq_refl fixed0)).
   pose(dom:=transitive _ _ _ _ domain(transitive _ _ _ _ to_raw to_write)).
   pose(tag:=transitive _ _ _ _(Workspace.field _ _ _ _ _ 0 nu)to_write).
   pose(grade:=transitive _ _ _ _(Workspace.field _ _ _ _ _ 1 nu)to_write).
   intros [|[|[|[|[|[|[|i]]]]]]];first[apply carry;lia|exact dom|exact tag|exact grade|exact eb|destruct i;apply zero]. }
 pose(next:=Contexts.extend G(bank p)(p 14)(p 15)(p 22)(w 1)(w 2)(a 1)(w 3)(a 2)(w 4)(w 5)(t 5)(w 7)(t 7)(w 8)
  (a 5)(t 0)(a 3)(a 9)y b site prev recv type_shift(and_left _ _ _ er)nu sm(receiver _ p 4 _ eq_refl fixed0)).
 pose(wf:=and_right _ _ _(and_right _ _ _(and_right _ _ _ next))).
 pose(ty:=LookupBanks.copy _ _ b 8 10 ltac:(simpl;tauto)ltac:(simpl;tauto)(zw _ _ b)_ _ type_shift).
 pose(lift:=Return.younger G z(p 12)(p 13)(p 14)(p 15)(p 16)(p 17)(p 12)(p 13)(p 14)(p 15)(p 16)(p 17)
  (w 1)(w 3)(w 4)(t 0)(a 9)(w 9)(w 5)(w 6)(w 7)(w 8)(t 5)(t 6)(t 7)
  dst recv labels dst recv labels op wf(and_left _ _ _ physical)(and_left _ _ _(and_right _ _ _ physical))ty paid ur xr yr).
 refine ((next,lift),_).
 pose(tov:=transitive _ _ _ _ to_raw cap).
 pose(cutoff:=transitive _ _ _ _(ArithmeticSuccessorDeductions.successor_monotone _ _ _(SurvivorStep.cut site))(F 0)).
 pose(full:=and_left _ _ _(and_right _ _ _ wire));pose(mk:=and_left _ _ _(and_right _ _ _(and_right _ _ _ wire)));
 pose(fm:=and_right _ _ _(and_right _ _ _(and_right _ _ _ wire))).
 pose(fld:=fun i(o:opcode) xs(h:derives G(LookupBanks.rows(bank p)10 o xs))=>transitive _ _ _ _(Workspace.field _ _ _ _ _ i h)cap).
 intros [|[|[|[|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]]]]] hi ne;try lia;
 first[apply zero|exact(transitive _ _ _ _ (F 0)tov)|exact(transitive _ _ _ _ cutoff tov)|
   exact(transitive _ _ _ _ (F 1)tov)|exact(transitive _ _ _ _ (F 2)tov)|exact(transitive _ _ _ _ (F 4)tov)|
   exact(transitive _ _ _ _ (F 5)tov)|exact(fld 1 _ _ mk)|exact(fits 8 ltac:(lia))|
   exact(fld 2 _ _ mk)|exact(fld 3 _ _ full)|exact(fld 3 _ _ mk)|exact(fld 3 _ _ fm)].
Qed.
Theorem write G p a w t z B R V H y
 (fixed0:derives G(fixed p))(parent:derives G(inputs p(coords intro_lam a)w))
 (shape:derives G(shapes a w t))(rank:derives G(ranks p a))(wire:derives G(wires p a w t))
 (physical:derives G(shifts p a w t))
 (ih:derives G(goal p(body_row a)))(fits:forall i,i<16->le G(w i)(p 25))
 (site:SurvivorStep.site G(bank p)(w 1)(w 2)(a 1)(w 3)(w 5)(t 5)(a 5)(t 0))
 (raw:derives G(model B R(Succ B)))(six:derives G(TypingProgram.model V R(Succ B)H))
 (decl:derives G(fact H(Succ V)Code[w 1;t 0;y]))
 (type_shift:derives G(LookupBanks.rows(bank p)8 Shift[Zero;w 7;t 7]))
 (paid:Install.fit G z(fields a w t))(ur:le G(it 512 z)(p 12))(xr:le G(it 512 z)(p 14))
 (yr:le G(it 30 z)(p 16)):derives G(answer p(coords intro_lam a)w).
Proof.
 destruct (prepare G p a w t z B R V H y fixed0 parent shape rank wire physical fits
   site raw six decl type_shift paid ur xr yr) as [[ctx raised] visible].
 exact (Binder.use_operand G p a w t fixed0 parent shape rank wire ctx raised ih fits visible).
Qed.
Print Assumptions prepare.
Print Assumptions write.
