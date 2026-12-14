(** Compare the operand and both formation choices on the prescribed tagger.
    The operand may have an arbitrary original classifier. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticModelCarrier ArithmeticCallArguments.
From ManuscriptFormedBinder Require Agreement FormationChoice.
From ManuscriptShiftChoice Require Grade.
From ManuscriptFormationOperator Require Carriers.
From ManuscriptHeightEquality Require Resources.
From ManuscriptLookupFull Require Rows Carry.
From ManuscriptFormationHeight Require Depth.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation U:=(unary TSort).
Local Abbreviation ext:=(binary GExtend).

Definition occurrence G e tags W R V H d D u A cap q h K x l
 (world:Agreement.trace G e tags)(old:derives G(model W R(Succ W)))(depth:derives G(Depth.model V H))
 (raw_room:le G W(e 0))(height_room:le G V(e 18))(clock:le G cap(e 8))
 (proof:derives G(Rows.rows W R V H(tj d D u A)cap q h K x l)):
 Agreement.occurrence G e tags d D u x.
Proof.
 pose(env:=and_left _ _ _(and_right _ _ _(Agreement.entry _ _ _ world))).
 pose(measured:=and_left _ _ _ proof). pose(tag:=and_right _ _ _ proof).
 refine(Agreement.Occurrence _ _ _ _ _ _ _ q A l h _ _ _ _).
 - exact(ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ raw_room old(Resources.original _ _ env)(and_left _ _ _ measured)).
 - exact(and_left _ _ _(Carry.ready _ _ _ _ _ _ _ _ raw_room(and_left _ _ _ tag)
    (Agreement.tagger _ _ _ world)(and_right _ _ _ tag))).
 - exact(Carriers.height _ _ _ _ _ _ _ depth(Resources.depth _ _ env)height_room(and_left _ _ _(and_right _ _ _ measured))).
 - exact(transitive _ _ _ _ (and_right _ _ _(and_right _ _ _ measured))clock).
Defined.

(** Both input typings can be converted independently before the family is replayed. *)
Theorem inputs G e tags W R V H K d D u A ds B a g n
 qu hu k u0 lu cf hf v b0 lb u1 b1 i
 (world:Agreement.trace G e tags)(src:derives G(model W R(Succ W)))
 (depth:derives G(Depth.model V H))(ws:le G W(e 0))(vs:le G V(e 18))
 (uc:le G k(e 8))(bc:le G v(e 8))
 (dn:derives G(row W R Natural[d;n]))(sn:derives G(row W R Natural[ds;Succ n]))(gr:derives G(row W R Natural[a;g]))
 (operand:derives G(Rows.rows W R V H(tj d D u A)k qu hu K u0 lu))
 (family:derives G(Rows.rows W R V H(tj ds(ext D A)B(U a))v cf hf K b0 lb))
 (arg:Agreement.occurrence G e tags d D u u1)(body:FormationChoice.selected G e tags ds(ext D A)B b1 i):
 derives G(And(Eq u0 u1)(And(Eq b0 b1)(Eq g i))).
Proof.
 pose(raw:=Resources.original _ _ (and_left _ _ _(and_right _ _ _(Agreement.entry _ _ _ world)))).
 pose(copy:=fun op xs=>ArithmeticModelCarrier.original_fact _ _ _ _ _ op xs ws src raw).
 pose(same:=Agreement.wires _ _ _ _ _ _ _ _ _ world(copy _ _ dn)
   (occurrence _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ world src depth ws vs uc operand)arg).
 exact(and_intro _ _ _ same(Grade.at_rows _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ world src depth ws vs bc
   (copy _ _ gr)(copy _ _ sn)family body)).
Qed.
Print Assumptions inputs.
