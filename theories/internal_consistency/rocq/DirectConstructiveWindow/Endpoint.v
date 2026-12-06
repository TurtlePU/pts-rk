From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Typing Context.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural.
From DirectWitness Require Observation.
From DirectWindow Require Import Window Ports Proposition Query Fixed Public Rectangle Order.
From DirectWindowSource Require Witness Export.
From DirectConstructiveWindow Require Search.
Import DirectRKernel.Core DirectRCommonCodes.CommonCodes DirectRStructural.Structural.

Definition ranges upper bound := Search.rectangle Export.dictionary Export.rules
 (Ports.public Witness.data) bottom_query upper bound.
Theorem readable upper bound p w (first:p<=upper)(second:w<=bound) :
 Public.run bottom_query Export.dictionary Export.rules p w (proj1_sig(ranges upper bound))<>None.
Proof.
 apply Public.returns;[exact(Fixed.root Witness.A Witness.data Witness.scoped)|
 exact(Fixed.nonempty Witness.data)|exact(Rectangle.member _ _ _ _ _ _ _ _ first second (proj2_sig(ranges upper bound)))].
Qed.
Definition at_pair p w :
 built ε(Arrow Export.K (Arrow(Fold.truth(Observation.accepts Witness.A p w))Bottom)).
Proof. rewrite <-Export.identifies;exact(Export.take _ (readable p w p w (le_n _) (le_n _))). Defined.
Definition refuter p w (hit:Observation.accepts Witness.A p w=true) : built ε(Arrow Export.K Bottom).
Proof. rewrite <-Export.identifies. apply(Export.take (Public.run_attack bottom_query Export.dictionary Export.rules p w
 (proj1_sig(ranges p w)))). apply Public.attack_returns;[exact hit|apply readable;apply le_n]. Defined.
Theorem application p w (hit:Observation.accepts Witness.A p w=true) :
 Typed ε (app(proj1_sig(refuter p w hit)) Export.t) Bottom.
Proof. exact(arrow_application _ _ _ _ _ (proj2_sig(refuter p w hit)) Export.typed). Qed.
Print Assumptions readable.
Print Assumptions at_pair.
Print Assumptions application.
