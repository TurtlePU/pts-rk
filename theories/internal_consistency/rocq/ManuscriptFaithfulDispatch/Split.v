(** The offered certificate survives inversion of the separate raw lookup. *)
From Stdlib Require Import List Lia.
From ManuscriptSourceTyping Require Faithful.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceTreeViews ArithmeticArgumentPruning
 ArithmeticBinaryConstructors ArithmeticCallArguments ArithmeticSourceModelWitnesses ArithmeticBoundedQuantifierBlocks.
From ManuscriptArithmeticDecoration Require TagPackets.
From ManuscriptArithmeticTyping Require HeadFacts.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation row Q R op xs:=(fact R(Succ Q)op xs).
Local Abbreviation ext:=(binary GExtend).
From ManuscriptLookupPhysical Require Cases.
From ManuscriptFaithfulDispatch Require Introduce.

Definition predecessor G Q R C A i Y k X:=
 (derives G(Eq i(Succ k)) * derives G(row Q R Lookup[ext C A;Succ k;Y]) *
  derives G(row Q R Lookup[C;k;X]) * derives G(row Q R Shift[Zero;X;Y]) *
  derives G(Le k Q) * derives G(Le X Q))%type.
Definition newest G Q R C A i Y:=
 (derives G(Eq i Zero) * derives G(row Q R Lookup[ext C A;Zero;Y]) *
  derives G(row Q R Shift[Zero;A;Y]))%type.

Theorem lookup G Q R C A i Y offered Z (raw:derives G(model Q R(Succ Q)))
 (hit:derives G(row Q R Lookup[ext C A;i;Y]))(keep:derives G offered)
 (zero:forall J f,mv G J f->derives J(rename_formula f offered)->
  newest J(rn f Q)(rn f R)(rn f C)(rn f A)(rn f i)(rn f Y)->derives J(rename_formula f Z))
 (succ:forall J f,mv G J f->forall k X,derives J(rename_formula f offered)->
  predecessor J(rn f Q)(rn f R)(rn f C)(rn f A)(rn f i)(rn f Y)k X->derives J(rename_formula f Z)):
 derives G Z.
Proof.
 eapply(Cases.split G Q R C A i Y Z raw hit).
 - intros J f m eq shift;apply(zero J f m(m _ keep)).
   pose proof(m _ hit)as lk;rewrite fact_rename in lk;cbn [map rename_term]in lk;rewrite ArithmeticBinaryConstructors.binary_rename in lk.
   exact((eq,ArithmeticCallArguments.three_equal _ _ _ _ _ _ _ _ _ _ (eq_reflexivity _ _)eq(eq_reflexivity _ _)lk),shift).
 - intros J f m k X eq tail shift;apply(succ J f m k X(m _ keep)).
   pose proof(m _ hit)as lk;rewrite fact_rename in lk;cbn [map rename_term]in lk;rewrite ArithmeticBinaryConstructors.binary_rename in lk.
   pose(full:=ArithmeticCallArguments.three_equal _ _ _ _ _ _ _ _ _ _ (eq_reflexivity _ _)eq(eq_reflexivity _ _)lk).
   exact((((((eq,full),tail),shift),Payment.within _ _ _ _ _ 1 tail),Payment.within _ _ _ _ _ 2 tail)).
Qed.

Definition formed Q R H dn C A (p:env):=Faithful.formed Q R H dn(ext C A)(p 1)(p 2)(p 3)(p 4)(p 5)(p 6).
Lemma formed_ren Q R H dn C A p f:rename_formula f(formed Q R H dn C A p)=
 formed(rn f Q)(rn f R)(rn f H)(rn f dn)(rn f C)(rn f A)(act f p).
Proof. unfold formed;rewrite Introduce.formed_ren,ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.

Theorem input G Q R H dn C A p Z(raw:derives G(model Q R(Succ Q)))
 (offer:derives G(Faithful.input Q R H dn(ext C A)p))
 (zero:forall J f,mv G J f->let b:=act f p in derives J(formed(rn f Q)(rn f R)(rn f H)(rn f dn)(rn f C)(rn f A)b)->
  newest J(rn f Q)(rn f R)(rn f C)(rn f A)(b 0)(b 1)->derives J(rename_formula f Z))
 (succ:forall J f,mv G J f->let b:=act f p in forall k X,derives J(formed(rn f Q)(rn f R)(rn f H)(rn f dn)(rn f C)(rn f A)b)->
  predecessor J(rn f Q)(rn f R)(rn f C)(rn f A)(b 0)(b 1)k X->derives J(rename_formula f Z)):
 derives G Z.
Proof.
 eapply(lookup G Q R C A(p 0)(p 1)(formed Q R H dn C A p)Z raw(and_left _ _ _ offer)(and_right _ _ _ offer)).
 - intros J f m h branch;rewrite formed_ren in h;exact(zero J f m h branch).
 - intros J f m k X h branch;rewrite formed_ren in h;exact(succ J f m k X h branch).
Qed.
Print Assumptions lookup.
Print Assumptions input.
