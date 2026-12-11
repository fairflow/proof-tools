# Three aids in the browser: the jitterbug lattice, the orrery, bigraphs

*One page on the three aids that run in a browser with nothing to install.
Each has its own page and source; the guide
[projects.fairflow.co.uk/visual-aids](https://projects.fairflow.co.uk/visual-aids/)
lists them with what each needs. This chapter adds only how each one works.*

## The jitterbug lattice

[The page](https://projects.fairflow.co.uk/jitterbug-lattice/) ·
[source and notebooks](https://github.com/fairflow/jitterbug-lattice)

Fuller's jitterbug is eight rigid triangles joined at their corners. When
the triangles twist, an octahedron opens through an icosahedron into a
cuboctahedron. The page fills space with jitterbugs, one per cell of a
cubic lattice, with neighbours sharing corners, and moves the lattice
through its phases.

**How it works.** The lattice is a framework: rigid triangles, with ball
joints where they meet. Its corners slide like beads along three families
of fixed rods. Each triangle screws along its own normal, and neighbours
turn in opposite senses. With identical cells, the three bead offsets are
the only freedom, so the lattice has three degrees of freedom.

The *mode viewer* asks the general question for the block on screen: in
which ways can it flex with every triangle kept rigid? It builds the
block's rigidity matrix (one row per edge), takes the null space, and
removes the six rigid motions. What is left are the infinitesimal
mechanisms. To find which of them are real motions, the page follows each
one with every edge length held fixed, projecting back onto the null space
at each step. It reports the cosine between the path taken and the mode:
near 1 means a rigid path leaves along that mode.

The model was worked out first in Mathematica. Section 4 of
`mathematica/FlowerLattice.wl` specifies the page, function by function,
so the two agree on the names and counts of the modes.

## An orrery for retrograde motion

[The page](https://fairflow.co.uk/astro/retrograde/) ·
[source, `src/render/orrery.ts`](https://github.com/fairflow/astro/blob/main/src/render/orrery.ts)

Seen from the Earth, a planet now and then stops and moves backwards
against the stars. The orrery shows the planets from above the ecliptic,
inside a ring of the zodiac. Each planet has its own lane, in which its
direction as seen from the Earth is drawn as time runs.

**How it works.** Positions come from the astronomy-engine library. The
direction drawn is the one from the Earth to the planet, from their
heliocentric positions. In its lane, the planet's direction at a past time
is drawn at a radius that shrinks with age: now is at the outer edge, and
one synodic period ago at the inner edge. The track is therefore a spiral
in time. When the planet's longitude runs backwards, the track does not
retrace itself; the loop opens out across the lane, drawn in its own
colour.

The stations, where the motion turns, are found by sampling the speed
every two days and refining each change of sign against the ephemeris to
about a second. Two days cannot miss a station, since the shortest
retrograde spell, Mercury's, lasts at least 19 days. Distances are to
scale out to Mars and logarithmic beyond, so Pluto and Mercury fit on one
plate. A circular model with idealised orbits can replace the ephemeris,
for teaching.

## Bigraphs

[The tutorial](https://projects.fairflow.co.uk/locus/tutorial/bigraph-tutorial.html) ·
[the dining philosophers, animated](https://projects.fairflow.co.uk/locus/animation/dining.html) ·
[library, locus-lib](https://github.com/fairflow/locus-lib)

Milner's bigraphs model systems whose parts are both placed (nested
inside one another) and linked, and which change by reaction rules. The
tutorial introduces them in pictures, as the library defines them. The
animation plays the dining philosophers and the alternating bit protocol,
one reaction per step, beside the graph of all reachable states.

**How it works.** locus-lib formalises bigraphs after Jensen and Milner's
report TR-580. Its simulator, `BigraphSim`, works with bigraphs as finite
data and is built as in chapter 3.2:

* the matcher, which is not trusted, proposes each occurrence of a rule
  with a certificate, a decomposition of the agent into context, redex and
  parameter;
* a checker, proved sound (`Occ.sound`), accepts or rejects it.

So every run is a chain of reactions of the library's reactive system
(`run_sound`), whatever the matcher did.

On the animation page, each verdict (that the naive protocol deadlocks,
that the repaired one does not, and that the fair one keeps every
philosopher able to eat) is a theorem. Those models are in the project's
main repository, which is not public yet; the library and simulator they
use are public. [Neolingo](https://projects.fairflow.co.uk/locus/neolingo/)
runs a model of the same kind, compiled from Lean to WebAssembly, as the
engine of a language-practice page.

## Where next

* The guide: [projects.fairflow.co.uk/visual-aids](https://projects.fairflow.co.uk/visual-aids/).
* The repositories' READMEs: [jitterbug-lattice](https://github.com/fairflow/jitterbug-lattice),
  [astro](https://github.com/fairflow/astro), [locus-lib](https://github.com/fairflow/locus-lib).
* The header of `BigraphSim/Match.lean` in locus-lib: what the matcher
  searches for, and what is proved about it.
