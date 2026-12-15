"""Numerical evolution of the paper's rational four-state example.

Run python -m pip install numpy Pillow and then python make_motion.py.
The GIF is written next to this file.
"""

from math import cos, pi

import numpy as np
from functools import lru_cache
from pathlib import Path

from PIL import Image, ImageDraw, ImageFont

SIZE = (840, 420)
S = 2
NAVY, TEXT, DIM = "#0B192B", "#FFF8E8", "#AEC3D9"
MINT, GOLD, CORAL = "#57E1C5", "#FFCA61", "#FF8977"
GRID = "#2A435F"


@lru_cache(None)
def font(size, style):
    windows, dejavu = {
        "body": ("segoeui", "DejaVuSans"),
        "bold": ("segoeuib", "DejaVuSans-Bold"),
        "mono": ("consola", "DejaVuSansMono"),
    }[style]
    for name in (f"C:/Windows/Fonts/{windows}.ttf", f"{dejavu}.ttf"):
        try:
            return ImageFont.truetype(name, S * size)
        except OSError:
            pass
    return ImageFont.load_default(size=S * size)


class Canvas:
    def __init__(self):
        self.image = Image.new("RGB", tuple(S * n for n in SIZE), NAVY)
        self.draw = ImageDraw.Draw(self.image)

    def label(self, x, y, text, size=17, color=TEXT, style="body", anchor="lm"):
        self.draw.text((S*x, S*y), text, color, font(size, style), anchor=anchor)

    def line(self, pts, color=GRID, width=1):
        self.draw.line([(round(S*x), round(S*y)) for x, y in pts],
                       color, round(S * width), joint="curve")

    def dot(self, x, y, r, color):
        self.draw.ellipse(((x-r)*S, (y-r)*S, (x+r)*S, (y+r)*S), color)

    def render(self):
        return self.image.resize(SIZE, Image.Resampling.LANCZOS)


COUNT = 96
levels = np.array([0, 1, 13, 150])
bath = (19/21)**levels
equilibrium = bath/bath.sum()
coupling = np.zeros((4, 4))
coupling[np.triu_indices(4, 1)] = [.01646, 2.504, 2.648, 29.12, 2.928, 3.044]
M = bath[:, None]*(coupling + coupling.T)
M -= np.diag(M.sum(axis=0))
assert np.allclose(M @ equilibrium, 0)
assert np.allclose(M*equilibrium, (M*equilibrium).T)

# Symmetrize the column generator using detailed balance.
root = np.sqrt(equilibrium)
rates, basis = np.linalg.eigh(M*root/root[:, None])
assert np.isclose(rates[-2], -1.21992823)


def coefficients(q):
    weights = q**levels
    return basis.T @ ((weights/weights.sum() - equilibrium)/root)


hot, cool = coefficients(499/500), coefficients(179/180)
assert .0122379 < abs(cool[-2]/hot[-2])-1 < .0122380


def distance(t, initial):
    displacement = root*(basis @ (np.exp(t*rates)*initial))
    return np.abs(displacement).sum()/2


def gap(t):
    return 100*(distance(t, hot)/distance(t, cool)-1)


# Locate the crossing in the displayed time window by bisection.
start, stop = .4, 1.6
lo, hi = start, stop
assert gap(lo) > 0 > gap(hi)
for _ in range(50):
    trial = (lo+hi)/2
    if gap(trial) > 0:
        lo = trial
    else:
        hi = trial
crossing = (lo+hi)/2
assert .65 < crossing < .68


def xy(t, percent):
    return 86+455*(t-start)/(stop-start), 255-49*percent


def curve(a, b):
    return [xy(t, gap(t)) for t in np.linspace(a, b, 220)]


above, below = curve(start, crossing), curve(crossing, stop)


def frame(i):
    # Replay one forward pass after a pause at each end.
    fraction = min(1, max(0, (i-5)/(COUNT-18)))
    t = start+(stop-start)*(1-cos(pi*fraction))/2
    c = Canvas()
    c.label(34, 33, "When the hotter start pulls ahead", 26, TEXT, "bold")
    c.label(805, 34, f"Time  {t:.3f}", 20, GOLD, "mono", "rm")
    c.line([(34, 65), (806, 65)])
    c.label(35, 88, "Extra distance of the hotter start, relative to the cooler one",
            16, DIM)
    c.line([(569, 87), (569, 366)])
    for path, fill in [(above, "#462D33"), (below, "#113A40")]:
        points = path+[(path[-1][0], 255), (path[0][0], 255)]
        c.draw.polygon([(x*S, y*S) for x, y in points], fill)
    for tick in [-1, 0, 1, 2, 3]:
        x, y = xy(start, tick)
        c.line([(x, y), (541, y)], DIM if tick == 0 else GRID)
        c.label(x-13, y, f"{tick:+}%" if tick else "0%", 16, DIM, "mono", "rm")
    for time in [.4, .6, .8, 1., 1.2, 1.4, 1.6]:
        x, _ = xy(time, 0)
        c.line([(x, 330), (x, 335)])
        c.label(x, 350, f"{time:.1f}", 16, DIM, "mono", "mm")
    c.label(312, 388, "Time in the bath", 17, DIM, "body", "mm")
    c.line(above, CORAL, 3)
    c.line(below, MINT, 3)
    xc, yc = xy(crossing, 0)
    c.dot(xc, yc, 5, TEXT)
    c.line([(xc+3, yc-5), (xc+34, 210), (xc+60, 210)], TEXT, 1.5)
    c.label(xc+67, 210, f"Tie at {crossing:.3f}", 17, TEXT, "bold")
    delta = gap(t)
    x, y = xy(t, delta)
    c.line([(x, y), (x, 329)], GOLD, 1.5)
    c.dot(x, y, 9, NAVY)
    c.dot(x, y, 6, GOLD)
    c.label(596, 103, "Distance to equilibrium", 17, TEXT, "bold")
    c.label(596, 128, "Total variation", 16, DIM)
    for y, name, initial in [(173, "Hotter", hot), (213, "Cooler", cool)]:
        c.label(596, y, name, 18)
        c.label(798, y, f"{distance(t, initial):.5f}", 21, TEXT, "mono", "rm")
    c.line([(596, 249), (800, 249)])
    color = CORAL if delta > 0 else MINT
    c.label(596, 288, f"{delta:+.2f}%", 33, color, "mono")
    c.label(596, 330, "Hotter is farther" if delta > 0 else "Hotter is closer",
            19, color, "bold")
    return c.render()


def save():
    # Keep one palette throughout so the labels do not shimmer between frames.
    palette = frame(0).quantize(colors=112)
    frames = [frame(i).quantize(palette=palette, dither=Image.Dither.NONE)
              for i in range(COUNT)]
    frames[0].save(Path(__file__).with_name("motion.gif"), save_all=True,
                   append_images=frames[1:], duration=70, loop=0, disposal=1,
                   optimize=True)


if __name__ == "__main__":
    save()
